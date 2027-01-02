# What can go wrong with a fleet of robots that assist within limits

*2 January 2027, written at the user's request.* Which failures of the overall approach can this
project treat with mathematics, and which need something else? Section 7 derives work from the
answer. Names in code font are theorems or definitions on `main`. **[Lean]** means proved there,
**[by hand]** that there is a short proof but no file yet, **[numerically]** computed in floating
point. How grave a failure is and in which order the tasks come are judgements. Nothing here chooses
a metric, a limit or an allowance (rulings 46 and 119); such questions are marked **[normative]**.

Contents: 1. In short. 2. The conditions of the theorems. 3. What is proved. 4. What can go wrong.
5. What needs other solutions, and how good they have to be. 6. What this says about the approach.
7. Tasks. 8. What not to do. 9. References.

## 1. In short

**The approach.** Each robot of a fleet has its own hierarchy of models and may tell the others what
it knows. It softly helps some people, its principals. Three limits hold it back: the power of all
people must not fall; the overseers, who may be other people, must not lose the means to steer; and
what the robot contributes to listed harms must stay small. For each limit it keeps an account with
an allowance (`notes/proposed-rule.md`, Section 9).

**What is proved is a promise with conditions.** For any number of robots and of choices, a listed
harm is at most as likely as if all robots kept to a common default plan, for example "off", plus
the sum of their allowances, plus the errors of their models. This holds whatever people do. Power
and steering have promises of the same kind (Section 3). So the approach fails in one of two ways: a
condition is false, or the limits do not measure what matters.

**Seven failures are grave, and mathematics can do something about each of them.** Since this report
was first written, it has done so for all seven.

1. The part of a robot that proposes actions follows other aims, or knows more than the part that
   checks them (tasks 1, 2; done). Other aims alone do no harm beyond the allowances. Each bit that
   the robot knows and the checker does not can double the harm, unless the prices are the greatest
   ones over all that the robot may know.
2. People come to depend on the fleet. Then the limit on power itself speaks against a stop order
   (task 3; done). If all prices are measured from "off", a stop order costs nothing, and nobody is
   worse off than with a fleet that was never on.
3. The fleet gives a small group the means to rule over everybody else, or it gathers such means
   itself. As long as the model does not expect anybody to use them, no account pays (task 4; done).
   The remedy: each robot pays for the worst that could be done with them. Then it does not matter
   when somebody takes over robots: a harm is at most as likely as under the worst plan for this
   that could be made on the first day, plus the allowances.
4. Thousands of robots fail at the same moment, because they share one model. Limits on single harms
   say next to nothing about that (task 5; done). "At least `k` persons at once" has to be on the
   list of harms itself, and groups of robots must not share their errors.
5. One lying robot, evidence that is counted twice, or a world that somebody made up misleads the
   whole fleet (task 6; done). Among `2f + 1` robots `f` liars do no harm, and a made-up world does
   none if each action pays its full price in each world.
6. The overseers could stop it but cannot see that they should, or the fleet tolerates so many
   faults that it also tolerates their orders (task 7; done). The theorems say how many overseers it
   takes, and how well they have to see.
7. One person loses everything, and the power of all does not fall. With ξ = 1 and 10 bits for each,
   it is enough that 1.5 million others gain 0.001 bits (task 9; done). An account for each person
   prevents it.

**One inequality now has a term for each thing that can go wrong** (task 12, Section 5). So it can
be said of each part how good it has to be.

**What mathematics cannot deliver:** that the robots that are built follow the rule, that the models
are right, that the list of harms is complete, that every robot is registered, that accounts and
orders cannot be forged, and who sets the allowances and oversees the overseers. The theorems say
how good each of these has to be (Section 5).

**What to do.** Twelve tasks with exact statements (Section 7) are done. A second round of seven
tasks follows there, and three of them are done. What robots keep secret costs people power, and the
accounts do not notice it, unless each robot pays for the goal that suffers most (task 13). Models
that are right for the behaviour they cause (task 15), and what the limits cost in help (task 17).
Open are an alarm that turns any error of a model into either a warning or little harm (task 14), an
attacker who moves (task 16), wishes that change (task 18) and trials in stages (task 19).

## 2. The conditions of the theorems

| | condition | where it is in the theorems |
|---|---|---|
| C1 | *A common plan.* Each robot knows its part of a default plan, for example "off", and can always carry it out. | the plan `d`, on every menu |
| C2 | *A complete list.* Each harm that matters is on the list, and the model shows whether it has happened, or how likely it still is at the end of the model's time. | the numbers at the end of a play |
| C3 | *Models.* In each step a model misplaces at most the chance δ, or the world is one of several candidate models. | `World.Near`, `nearWorst_of_models` |
| C4 | *Common tables.* All robots use one table of how bad each situation is if all keep to the plan. | `Team.lotBy` |
| C5 | *The rule is followed.* A robot does nothing that its accounts cannot pay for. | `Team.Affords`, `Team.Covered` |
| C6 | *Everybody counts.* All robots keep accounts, and the allowances have a fixed sum. | the sums over `Rb` |
| C7 | *Sight.* A robot knows the situation that it is in. | the rule reads the situation |
| C8 | *People.* Power is computed from what people are expected to do. (For harm, the promise also holds for the worst that they may do.) | the hierarchy; `Reactions` |
| C9 | *Overseers.* They see what is going on, and their orders arrive in time. | the orders in each situation |
| C10 | *Who counts.* Persons, weights, overseers and allowances are given. | data |

## 3. What is proved

All **[Lean]**. `A_ij` is the allowance of robot `i` in the account `j`. Formulas and conditions
stand with the tasks in Section 7.

### 3.1 The promise

| promise | theorem |
|---|---|
| *Together.* Each person keeps at least the share `1 − ∑_i A_ih` of the number `V_h` behind their power. The power of all, what each overseer can still prevent, and the chance of each listed harm are worse than under the plan by at most what the sum of the allowances permits. This holds for what the robots will really do, for any number of choices. | `Team.Affords.promise` |
| *Misuse.* Whatever people do, also with the worst aims, a listed harm is at most as likely as they could have made it under the plan, plus `∑_i A_ij`. So the fleet adds at most this sum to what malicious people can do without it. | `Team.Affords.play_le` |
| *In every single play* the degree of responsibility of all robots together is at most the part of the plan in it plus the sum of the allowances. | `Team.Affords.degree_le`, `Team.Covered.degree_le` |
| *No voids.* With an arrangement nothing gets worse without a charge. Without one, a harm that no single robot can change excuses them all. | `Team.rise_le_charges`; `excused_of_strength` |
| *Beside robots without limits* that can make a number worse by at most σ per choice: σ for each choice to come. | `Team.beside` |
| *Day after day* one allowance is enough, if the accounts are carried over. With constant strengths of the limits no promise lasts. | `Series.Fine.happens_le`; `Vase.no_promise` |
| *People can rely on it.* A robot that tosses a coin between two equally good doors has to pay for the toss. Otherwise nearly all power could go. | `Doors.toss_costs`; `Doors.power_is_gone` |

### 3.2 Checkers, tables and models

| promise | theorem |
|---|---|
| *Any table will do* that passes a local check in each situation. It need not come from the robot's model. | `OpenHier.KeepsAccount.endMem_le` |
| *A black box may propose the actions,* with any memory, aims and common lots, if a small program checks each of them against the accounts. The world may be any mixture of several candidate models. There is no error term. | `Prices.Tested.harm_le`, `Team.Covers.harm_le` |
| *What the robots know and the checkers do not.* With mean prices `b` hidden bits can multiply this bound by `2^b`, and by no more. If each checker takes the greatest price over all situations that look the same to it, the factor is gone. | `Told.harm_le_of_signals`, `Boxes.attained`; `Prices.Tested.harm_le_of_views` |
| *Rough models* with errors `δ_i` and a common table with the error `δ'` add `n (2 ∑_i δ_i + δ')` in `n` steps. With a table of its own for each robot there is no such bound. | `Team.Affords.harm_world`; `Pile.own_tables_fail` |
| *The choice looks for the errors.* A soft choice of strength `b` prefers the actions whose price the table puts too low. If the errors are right on average and at most `e` in size, what is really paid exceeds what the table says by at most `b·e²` per choice on average. | `overpayment_bounds`; exactly, for normal errors: `gaussianOverpayment_eq` |
| *New tables during the play* add the mean sum of the jumps from the old table to the new one. They add nothing if each new table is right on average given all that has happened, or if models are only struck off the list. | `Prices.moving_le`, `Prices.moving_le_of_fair`; `Team.harm_le_of_fewer` |
| *Several possible worlds.* If each action pays in each world the full price that it has there, the bound holds in each of them. So nobody can talk the robots into a harm by inventing a world. If what an action saves in one world pays for what it costs in another, a made-up world with half of the weight is enough for a disaster at no price. | `Prices.harm_le_in_each`, `Team.harm_le_in_each`; `MadeUp.disaster_for_nothing` |
| *All terms at once.* One inequality has the allowances, new tables, errors, slips of the checkers, robots without limits and common causes (Section 5). It is attained. | `WholeFleet.Delivered.harm_le`; `AllAtOnce.attained` |

### 3.3 What the robots tell each other

| promise | theorem |
|---|---|
| *Liars.* Let at most `f` of `N` robots lie about a price, and let each of the others report at least the true price and at most `e` more. If `N ≥ 2f + 1`, the same is true of the `(f + 1)`-th largest report. If `N ≤ 2f`, no rule at all can do this. | `kthLargest_guarantee_iff`, `no_price_rule_of_card_le_two_liars` |
| *Evidence.* If a model is struck off only when the evidence against it reaches `1/α`, a true one is ever struck off with at most the chance `α`, however often one looks. Reports that may hang together can be averaged. If they are multiplied, they can rule out the true model half of the time. | `WholeFleet.Delivered.chance_le_of_evidence`; `false_rejection_le`, `product_counterexample` |
| *Accounts may change hands,* robots may come and go, and messages may get lost, if the sender subtracts before it sends. If each new robot brings a fresh allowance, no promise is left. | `Prices.Tested.harm_le_moving`; `Heirs.no_promise` |

### 3.4 Persons, crowds and rulers

| promise | theorem |
|---|---|
| *One person and a crowd.* If only the sum over all persons is limited, one person can lose everything as soon as enough others gain a little. With an account for each person this cannot happen. If these accounts are empty, everybody has a veto. | `exp_crowd_nonrise_iff`; `team_zero_allowance_person_ge`, `all_personLoss_not_positive_iff` |
| *When single charges add up.* Charges "given what the others do" cover the damage of all together exactly if harms reinforce each other, charges "from where we stand" exactly if harms saturate. The charges by an arrangement always cover it. | `coversGiven_iff_supermodular`, `coversHere_iff_submodular`; `coversArranged_always` |
| *Power that a group could take.* Let each robot pay its greatest charge over all that the group may do, on a finite list. Then, whatever the group does, each person keeps the share `1 − ∑_i A_ih` of what they would have under the plan with the same conduct of the group. | `person_ge_all_conduct`; with a share for the worst case: `mixedValue_ge` |
| *Robots that somebody takes over,* at any moment and by what has happened so far. With the usual accounts the harm can then be sure, though nobody has paid anything. Let each robot also pay for what it adds to a second number: the chance of the harm if somebody takes over robots in the worst way, now or later, while all others keep to the plan. Then the harm is at most as likely as this number says on the first day, plus the allowances of the robots that were not taken over. | `Trap.cheap_harm`; `Prices.TestedAgainst.harm_le`, `Team.CoversAgainst.harm_le` |
| *Who waits can do more.* If it is not known beforehand which robots will be taken over, this number can be greater than what any of the possible sets can do from the first day on, but at most as many times as there are largest sets. | `Wait.harm_sure`; `Team.worstSeized_le_sum`, `Team.worstSeized_first_day` |
| *Secrets.* All that the robots do may depend on something that people do not know. This costs a person at most `(1 − 1/ζ) H` bits of power more than the accounts allow, with the entropy `H` of what they do not know, and the accounts do not notice it. The loss does not arise if the robots pay for the lottery that people see, or for the goal that suffers most. | `bits_secretV_ge`, `SecretDoors.accounts_do_not_see_it`; `KeepsSeen.person_ge`, `Team.Affords.secret_chances` |

### 3.5 Steering

| promise | theorem |
|---|---|
| *A stop at any moment.* Let all prices be measured from "off", and let a rule that reads the situations so far say from when on the fleet is off. Then the promises hold, compared with a fleet that was never on. | `PublicStop.promise`; for harms also if the rule reads what the robots have done: `historyStop_play_le_plan` |
| *A stop order that costs power.* If the limit on power is measured from the own present level, several behaviours may fit, and the one with the greatest level hardly ever obeys. | `report_three_solutions`, `report_greatest_rarely_obeys` |
| *To see.* Whatever rule an overseer follows, the chance to stop a harmful course exceeds the chance to stop a harmless one by at most the distance between the chances of what the overseer sees in the two cases. If one of `N` robots is broken and `k` are looked at, this is `k/N`. | `isGreatest_eventGap_totalVariation`, `ruleGap_bestRule`; `sampled_ruleGap_le` |
| *To outvote and to reach.* If `f` overseers are captured and `u` cannot be reached, a stop by vote works exactly if there are at least `2f + u + 1`. A fleet that tolerates `f` faults is steered only through more than `f` robots. | `oversightQuorum_exists_iff`; `card_f_lt_of_canSteerWith` |

## 4. What can go wrong

Sorted by where the error comes in. After each name stands what can be done:
**proved**: a theorem covers it if the conditions hold; **task n**: mathematics that this project
can do (Section 7); **shared**: mathematics says how good something has to be, and something else
has to deliver it (Section 5); **other**: it needs other solutions. The lists of Amodei et al.
(2016) and Hammond et al. (2025) were used as a check.

### 4.1 The limits do not measure what matters

1. **A crowd pays for one person** (proved; task 9). If only the sum over all persons is limited,
   one person can lose everything while enough others gain a little. With 10 bits for each and a
   gain of 0.001 bits this takes 1.5 million others for ξ = 1 and 760 million for ξ = 2
   **[numerically]**. Those who gain can be the principals, and whoever has no robot pays. An
   account for each person prevents it. If it is empty, everybody has a veto. **[normative]** who
   gets one, and how much it holds.
2. **Power that others could take away** (proved for groups with a finite list of conducts; task 4).
   The fleet gives a group, such as owners, overseers or a state, the means to block everybody else.
   If the model does not expect the group to use them, nobody's power falls, and no account pays.
   Davidson et al. (2025) describe how a few people could seize a state in this way. Pettit (1996)
   calls it domination: others *can* interfere, whether they do or not. The gap is closed if each
   robot pays its greatest charge over all that the group may do. For listed harms it is closed
   anyway, since the promise holds for the worst that people may do. **[normative]** which groups.
3. **Power that the fleet itself could take** (proved; task 4). Year by year the robots gather
   tools, rights and knowledge. Nobody's power falls, since nobody expects them to misuse these
   things. But if some robots are taken over, or have learnt other aims, this decides how much
   damage they can do. How much that is, is a number like any other, and the common plan does not
   raise it. So it has an account of its own, and then it does not grow with time. What is asked: it
   has to be known how many robots can be taken over together. If all have the same weak point, it
   is all of them, and no account lowers the number.
4. **Power that hangs on the fleet** (proved in an example; task 3). Year by year the robots take
   over what people used to do. With the fleet the power of people rises, and what they could do
   without it disappears. No limit on power notices, until somebody wants to switch the fleet off
   (entry 36). An account that is measured from "off" pays for it each year.
5. **Power on paper** (shared). Options count although people do not know of them, do not understand
   them or never learnt to use them. The metric can read what people believe (`powerUnderCredence`,
   `notes/example-mind.md`), but somebody has to find out what they do believe.
6. **Wishes that suit the robot** (open; task 18). A robot that helps people to get what they want
   has a reason to make them want what is easy. The limits do not read wishes, so they are not
   deceived. The help is.
7. **A harm that nobody listed**, or one that comes after the end of the model's time (shared).
   The value at the end has to contain what comes later. No theorem can show that a list is
   complete. In one example all conditions of Section 5 hold and the listed harm is impossible,
   while another one happens for sure (`missing_harm_counterexample`). In a second one the harm
   comes after the end of the model's time (`post_horizon_harm_counterexample`).
8. **Harm in crumbs** (proved; over persons: task 5). A harm is divided among
   robots, steps or persons until each part is too small to be noticed. Over robots and steps the
   accounts add it up (`Team.Covered.sum_le`). Over persons they do so only if the list says
   "somebody" or "how many", and not only "this person".
9. **Limits become targets** (proved: the sum holds; shared). A robot that plans ahead has no reason
   to leave anything in an account that is about to lapse. Whoever sets an allowance has to reckon
   with its full use.
10. **The present order for ever** (**[normative]**, shared). "No loss in steering" protects the
    overseers of today, and "no loss against the plan" what people have today. A new government is a
    loss for the old one. The limits can speak of offices in the place of persons. Who holds an
    office is up to institutions.

### 4.2 A robot's model is wrong

11. **A small error in each step** (proved). `n` steps with the error δ add up to `n·δ`, and this is
    attained (`Pile.error_attained`). Errors that are independent and right on average add only
    about `√n·δ` (`KeepsLimits.harm_apart_rare`).
12. **The choice looks for the errors** (proved; task 11). A table can be right on average and still
    wrong on average for the action that is taken, because the robot prefers actions whose price the
    table puts too low. Smith and Winkler (2006) call this the optimizer's curse. A soft choice of
    strength `b` then pays on average up to `b·e²` more than the table says, where `e` is the
    greatest error. So a stronger limit looks for errors more eagerly.
13. **A level that hides** (proved for listed harms). A coarse level sees the mean over many fine
    situations, and a disaster in one of them disappears in the mean. And a robot that would have to
    pay more if it looked closely has a reason not to look. With the greatest price over the fine
    situations both are gone (`Prices.Tested.harm_le_of_views`, `Prices.coarse_finer`). But then
    each action is as dear as in its worst case.
14. **People are not as expected** (proved for harm; shared for the rest). They trust the robots too
    much, resist them or exploit them.
15. **The fleet changes the world that its models describe** (open; task 15). The models were learnt
    before the fleet was there. A forecast on which all robots act can make itself true or false
    (Perdomo et al. 2020), and robots that react to each other can drive each other into a crash.
16. **A better model comes** (proved; task 8). All tables change, and the promise speaks of the old
    ones. What is added is the jump from the old table to the new one. On average it is 0 if the new
    model is right on average, given all that has happened. But a robot that may choose the moment
    or the model takes the cheapest one (entry 12). Then each table has to be sound by itself.

### 4.3 Robots tell each other what they know

Some exchange is needed: without a common table the promise breaks (`Pile.own_tables_fail`). But it
opens new ways to fail.

17. **The same evidence counts twice** (proved; task 6). Two robots report what they have from one
    source, or each one reads it off what the other does, and all follow (Bikhchandani et al. 1992).
    Reports that may hang together can be averaged, but not multiplied.
18. **The same error in all** (proved: what sharing does, and what separate groups gain; task 5).
    One shared model can be better on average than a thousand separate ones. But when it is wrong,
    it is wrong everywhere at once. Kleinberg and Raghavan (2021) show that even a better common
    model can make the decisions of all together worse. And separate teams make the same mistakes
    more often than by chance (Knight and Leveson 1986). If groups of robots do not share their
    errors, a failure of many at once becomes rare, and a failure of a few becomes more frequent.
19. **One broken or lying robot** changes the tables of all (proved; task 6). If at most `f` robots
    lie, `2f + 1` reports are enough: the fleet pays the `(f + 1)`-th largest price.
20. **A world that somebody made up** (proved; task 6). A robot hears of a world in which doing
    nothing ends in disaster. If what an action saves there pays for what it costs elsewhere, half
    of the weight is enough for a disaster in the true world, and no account notices. If each action
    pays its full price in each world, inventing worlds can do no harm. But whoever invents a world
    in which helping is dangerous can still keep the robots from helping.
21. **Words change their meaning** (proved if all prices come from one fine table; shared). "Harm"
    on the level of one robot is not the same set of situations as on the level of another. Each
    checker may divide the situations in its own way (`Prices.Tested.harm_le_of_views`).
22. **The checker knows less than the robot** (proved; shared). What the robots tell each other does
    not reach the part that checks them. Then harm hides in the averages of the checker. In the
    theorem of task 1 this is the only thing that is asked about the part that proposes: the
    candidates have to contain the law of what follows *given all that it knows*. Each bit that is
    left out can double the harm, also if all accounts are empty (`Boxes.attained`). There are two
    ways out: the checkers are told what the robots are told, or the prices are the greatest ones.
    For the second somebody has to list what the robots may know.
23. **Everybody tries it once** (proved; trials in stages: task 19). A thousand robots each try the
    same risky thing because nobody passes on the result. Each trial is paid for, but one would have
    been enough.
24. **Talk that nobody can follow, and knowledge about people** (in part proved, tasks 4 and 13;
    else other). Whoever knows what I want can block me. If what a group could do with such
    knowledge is on the list of its conducts, entry 2 covers it. What robots keep secret also makes
    people less sure of what they can reach. Each secret bit costs them at most `1 − 1/ζ` bits of
    power, but the accounts do not notice it, unless each robot pays for the goal that suffers most
    (task 13). Nothing is proved about messages that overseers cannot read.

### 4.4 Many robots act at once

25. **Each alone is harmless, all together are not**, or no single one could have prevented it
    (proved; task 10). If two robots are needed for a harm, charges "from where we stand" find
    nobody at the start. If one is enough and two do it, charges "given what the others do" find
    nobody; Braham and van Hees (2011) call this a responsibility void. The charges by an
    arrangement always cover the whole damage.
26. **Several behaviours fit** (proved in part). Each robot does what is right if the others do what
    they do, and all end in the worst one. An arrangement or weak interplay leaves only one
    (`Team.careful_exactly_one`, `Team.obeys_exactly_one_of_weak`).
27. **A race** (proved for separate accounts; **[normative]** who gets how much). If all pay from
    one account, each has a reason to spend first, above all if the robots serve rivals.
28. **Copies, helpers, new versions** (proved; task 8; shared). If each starts with a fresh
    allowance, the harm comes almost surely after enough generations. If each gets a part of its
    maker's account, the promise stays. That every copy is registered has to come from elsewhere.
29. **A lost message** (proved; task 8). Two robots both believe that the rest of an account is
    theirs. This cannot happen if the sender subtracts before it sends. Then a lost message costs
    help, but no safety.
30. **A little chance of everything** (proved). A soft choice leaves each action some probability. A
    million robots that choose each second among 100 actions do each of them some day, unless the
    penalties grow. For one such act in a hundred years they have to exceed the gain by 40. Constant
    strengths do not keep a promise for ever, accounts do.
31. **Robots without limits beside them** (proved, `Team.beside`; shared).
32. **Robots conspire** (proved for listed harms, `Prices.Tested.harm_le`). The theorems ask nothing
    about why a robot chooses what it chooses. For harms they may also draw their lots together.
    What they know together counts as in entry 22. For the power of persons separate lots are still
    assumed, and there the lots themselves have a price.

### 4.5 The fleet cannot be steered

33. **They could stop it, but do not see that they should** (proved; task 7). What an overseer can
    prevent is computed for one who sees the situation. Whoever sees the same in the harmful and in
    the harmless case stops both equally often. How well the two can be told apart is a number, and
    it can have an account of its own.
34. **Too few eyes** (proved; task 7). The fleet grows, and the number of overseers does not.
    Whoever looks at `k` of `N` robots finds the one that is broken with the chance `k/N`.
35. **A fleet that survives faults survives orders** (proved; task 7). If it does not matter what
    ten robots do, it does not matter either what an overseer tells ten robots.
36. **A stop order costs too much** (proved; task 3). In the rule with the own
    present level as the reference, the price of obeying is the power that depends on the fleet. If
    the prices are measured from "off", a stop order costs nothing. (Hadfield-Menell et al. 2017
    study when a robot lets itself be switched off because it is unsure what people want.)
37. **Overseers are captured, quarrel or cannot be reached** (proved: how many it takes; task 7;
    shared). If `f` are captured and `u` cannot be reached, a stop by vote works exactly if there
    are at least `2f + u + 1`. For several overseers there are theorems on who can prevent what
    (`HierProposal.four_in_order`). If the losses of some are set off against the gains of others,
    one can lose everything at no charge (`exists_netLoss_transfer`).
38. **Orders come too late** (proved). Until then at most what the accounts hold is at stake.
39. **People stop watching** (other). The better a system works, the less its overseers pay
    attention and the less they can do when it fails (Bainbridge 1983).

### 4.6 The limits pull against each other

40. **Clean hands** (proved; **[normative]**). A robot does not step in, because stepping in could
    become its own harm, and the total harm is greater. `OpenHier.KeepsAccount.mixed_le` covers all
    versions between "I pay for what I do" and "I pay for what I let happen".
41. **Nothing is allowed** (proved). Measured from a common plan, the plan itself costs nothing in
    any limit (`excess_plan`), so no robot gets stuck. But if many robots share one allowance, each
    dares little. This is the price of caution.
42. **Threats** (proved; **[normative]**). "Help me, or I will do harm." If a limit counts what the
    robot lets happen, the threat works. Measured from "do nothing", the limits never speak for
    giving in (`HierProposal.plan_no_pull`), and never for a rescue either.

### 4.7 What is built is not what the theorems describe

43. **The robot has learnt other aims** (proved for listed harms: with checkers it then does at most
    what its accounts pay for, `Team.Covers.harm_le`; other for the rest).
44. **It computes only roughly** (shared).
45. **Somebody attacks it**: its accounts, its tables, its orders (other; mathematics in part). Of
    `2f + 1` reports or orders `f` may be forged (tasks 6 and 7). What captured robots can do is
    entry 3. A stolen key is one of the common causes in Section 5.

### 4.8 Society

46. **Influence slips away** (task 3 in part; other). People keep their options but are no longer
    needed for work, for the state or for culture, and with that they lose the means to change the
    course (Kulveit et al. 2025).
47. **Those with fewer limits win** (other). Limits cost help; how much, asks task 17. Owners who
    leave them out gain.
48. **Who decides?** (**[normative]**, other) About the persons who count, the harms on the list,
    the allowances, the overseers, and the day on which a fleet is switched on.

## 5. What needs other solutions, and how good they have to be

Let `N` robots with checkers act for `n` steps. Then a listed harm has at most the chance
(`WholeFleet.Delivered.harm_le`)

`f + A + G + J + n·(δ + σ + N·ε·b) + ∑_c P(c)`.

Here `f` is its chance under the common plan. If robots may be taken over, `f` is the number for the
worst plan to do so, as it stands on the first day (`Prices.withSeized_step`; entry 3). Each of the
other terms is owed by somebody. Take 10,000 robots and a year with 100,000 steps, and let one
disaster have at most the chance 0.001 in this year beyond `f`. The table says how good each part
has to be if it may use up all of this alone. In truth all of them have to share it.

| condition | what has to be delivered | term | how good | by whom or what | does a failure show? |
|---|---|---|---|---|---|
| C5 | robots that follow the rule: a checker slips with at most the chance `ε`, and a single action can raise the chance of the disaster by at most `b` | `n·N·ε·b` | `ε` at most `10⁻¹²/b`. What one action can do counts as much as how seldom a checker slips (`Fleet.Lawful.harm_le_of_small_slips`) | a small checker with a proof (task 1, done); hardware; robots that each reach little; training and interpretability for the rest | not in tests if `b = 1`: 95 % confidence takes 3·10¹² trials without a slip. With `b = 10⁻⁶` it takes 3·10⁶, which can be done |
| C3, C4, C7 | models, sensors and a common table that are wrong by at most `δ` per step | `n·δ` | `δ` below 10⁻⁸. If each robot has a model of its own, below 5·10⁻¹³ (`Team.Affords.harm_world`). Nobody has such models. With candidates there is no error term: in each step the world has to be one of the models on a list (`Team.Covers.harm_le`) | validation with data that the fleet has not made itself; several teams; margins; "stop if all candidates fail" | partly |
| C3 | the true model stays on the list | `P(c)` | 0.001, if a model is struck off only when the evidence against it reaches 1000 (`WholeFleet.Delivered.chance_le_of_evidence`) | the rule by which the robots learn | no |
| C3 | new models that are right on average, given all that has happened | `J` | then `J = 0` (`Prices.moving_le_of_fair`) | updates in stages, tests with fresh data | partly: each jump can be read off |
| C7 | what the robots know, and the checkers do not | a factor | no bit: one bit can double the harm (`Boxes.attained`). With greatest prices: a complete list of what the robots may know (`Prices.Tested.harm_le_of_views`) | checkers that read all that the robots read; robots that cannot send hidden messages | **no** |
| C2 | the list of harms, and the same meaning for all robots | — | no number | public debate, audits, reports of incidents | **no** |
| C6 | every robot, copy and helper has an account | `A + G` | on average 10⁻⁷ for each of the 10,000 robots. Fresh allowances for copies leave no promise (`Heirs.no_promise`) | law; identities for robots; markets for agents with audits (Tomašev et al. 2025) | partly |
| C6, C9 | accounts, tables and orders that cannot be forged | `P(c)` | at most `f` false ones among `2f + 1` (`kthLargest_guarantee_iff`, `relaySafe_exists_iff`) | cryptography, security | partly |
| task 5 | failures that are independent | `∑_c P(c)` | a common cause has at most the chance 0.001 in the year, or 10⁻⁸ in each step (`WholeFleet.Delivered.chance_le`) | several makers, data sets and designs; updates in stages | **no**, until it happens |
| — | others who have no limits | `n·σ` | all of them together at most 10⁻⁸ per step | law, treaties, liability | yes |
| C1 | a plan that can be carried out at any time | — | always | engineering; drills in which the fleet is switched off | yes, in a drill |
| C9 | overseers who see, can be reached and are not captured | — | at least `2f + u + 1`, if `f` are captured and `u` cannot be reached (`oversightQuorum_exists_iff`). What they see has to differ between a harmful and a harmless course (`isGreatest_eventGap_totalVariation`) | institutions, rotation, paid attention, drills | partly |
| C10 | persons, weights, allowances, overseers | — | **[normative]** | legitimate politics | — |

*How the numbers come about.* `0.001/n = 10⁻⁸`, `0.001/N = 10⁻⁷` and `0.001/(n·N) = 10⁻¹²`. If each
robot has a model of its own with the error `δ_i`, the term in Section 3.2 is `n·2·∑_i δ_i`, that is
`10⁵·2·10⁴·δ`. The trials: who has seen no slip in `m` trials can say with 95 % confidence only that
the chance is below `3/m` (Hanley and Lippman-Hand 1983). Kalra and Paddock (2016) draw the same
conclusion for cars that drive themselves.

The failures that do not show are the dangerous ones: a harm that is missing on the list, and a
common cause. For them there is no alarm in the data.

## 6. What this says about the approach

1. **For a large fleet precision cannot carry safety, structure can.** An error term that grows with
   robots times steps asks for models that nobody has. What helps is a checker that is small enough
   to be proved right, prices that hold for every candidate model, robots that each reach few
   people, and groups of robots that do not share their errors. A small reach of each single action
   also makes the checker testable: then a slip costs little, and it may be as frequent as tests can
   exclude (Section 5, first row).
2. **"Off" is a special plan.** Each robot knows its part without an agreement. The limits measured
   from it cannot be excused by what the robots do themselves, a stop order costs nothing, and
   nobody gets stuck. Its price: such a limit never asks a robot to save anybody **[normative]**. If
   "off" is dangerous, because people depend on machines already, an orderly retreat has to take its
   place.
3. **Sums hide persons, crowds and rulers.** One who loses everything, thousands who are harmed at
   once, and a few, people or robots, who could rule over all others: each of the three shows only
   in a number of its own.
4. **Share prices, keep models apart.** What the promise needs from the other robots are upper
   bounds for prices, and evidence with its source. Whole models bring the same error to all, and
   what only the robots know weakens their checkers.
5. **A limit is no better than the institution that sets it.** The mathematics moves trust to places
   where it can be examined. It does not create it. Dalrymple et al. (2024) divide the work in the
   same way: a model of the world, a list of what is to be avoided, and a checker.

## 7. Tasks

In the order of their weight. The statements stand here as they were first written, **[by hand]**
and mostly tested by small computations. What has been proved since then follows each of them. Each
task ends with a file, a row in `Trial/REGISTER.md` and a paragraph in the note that is named.

### Task 1. A small checker, and as little else to trust as possible

*Question.* What is left of the promise if the part that proposes actions is a black box?

*Statement.* For each limit `j` let `f_j` be *any* table with three local properties: at the end
`f_j` is at least the harm; a hand-over between models does not raise its mean; a joint action `a`
in the situation `s` raises its mean by at most `∑_i π_ij(s, a_i)`. The prices `π_ij` are not
negative, and a robot's part of the plan has the price 0. Each robot `i` has a checker that holds a
number `m_ij ≥ 0` for each `j`. Something proposes an action `x`. If `π_ij(s, x) ≤ m_ij` for all
`j`, the checker lets it pass and subtracts the prices. Otherwise the robot does its part of the
plan. Then `P(harm j) ≤ f_j(s₀) + ∑_i m_ij`, whatever makes the proposals: with any memory, with
common lots, and also if the robots conspire. One condition is left: the proposers do not know more
about the chance moves to come than the law in the third property (otherwise task 2 applies).

If the properties hold for every law in a set that contains the true one, no error term is left. If
a checker fails with at most the chance `ε` per choice, add `ε` times the number of robots times
the number of choices.

*Why.* The table plus what all accounts hold never rises on average.

*Build on* `OpenHier.KeepsAccount.endMem_le` (any table), `Team.Covered` and
`OpenHier.exists_covered` (any guide), `Team.le_sum_share` (a joint action). *New:* a proposer with
a memory and lots of its own; the set of laws; the slips; the checker as a function over `ℚ` that
runs, with a proof that it is the one in the theorem. For accounts of persons the checker has to
draw the lot itself, since there the lottery is what costs (`Doors.toss_costs`).

*Done when* theorem and program are in one file, an example runs, and a page lists what is still to
be trusted: the tables, the sight, the plan, the checker. *Known ideas:* Sha (2001), Prajna et al.
(2007), Žikelić et al. (2023), Greenblatt et al. (2024).

**Done, [Lean]:** `Trial/Rules/FleetChecker.lean` and `Trial/Rules/FleetModels.lean`.

- *The programs.* `Prices.check` is the checker. `Prices.Tested` is a test of prices and tables
  against a list of candidate laws, which a computer can carry out.
- *The promise* for every black box: `Prices.Tested.harm_le`; for tables with real numbers
  `Prices.guard_le`. Nothing weaker than the test will do (`Prices.tested_of_promise`), and the
  bound is attained (`Crew.attained`).
- *With the models of this project:* `Team.Covers.harm_le`. The table is the chance of the harm
  under the plan if in each step the worst candidate holds. It does not exaggerate
  (`Team.planned_attained`), and rational prices for it exist (`Team.exists_covers`).
- *Checkers that fail* with at most the chance `ε`: `Fleet.Lawful.harm_le_of_slips`. If a wrong
  action can raise the table by at most `B`, a slip costs only `ε·B`
  (`Fleet.Lawful.harm_le_of_small_slips`).
- *What is still to be trusted* stands at the head of the first file: the candidates, the sight, the
  list of harms and the plan, that nothing goes past the checkers, and that all robots have one.

### Task 2. What the checker does not know

*Question.* Prices are means over what the checker cannot see. What if the robot sees it?

*Statement.* (a) Let something be hidden, with a known law, and let the robot see signals about it
that can take at most `2^b` values in all. Then the bound of task 1 holds with the factor `2^b`, and
the factor is attained: one of `2^b` boxes explodes, opening a box has the price `2^(−b)`, and the
robot knows which one it is. (b) Let a table read the situation together with what the robot knows,
and let each price be the greatest one over all that the robot may know. Then the factor is 1. (c)
With mean prices a robot can be allowed more if it does not look. With greatest prices a finer view
never makes an action dearer, so there is no reason to look away. (d) For a coarse level: let the
price of an action in a coarse situation be the greatest of its prices in the fine situations that
belong to it. Then the promise of task 1 holds with the fine table, also if different robots divide
the situations in different ways.

*Why (a).* For each value of the signals the robot follows a behaviour that does not depend on what
is hidden. Add up over the values.

*Careful.* In (d) the greatest value of the *table* over a coarse situation is not enough. It can
rise at a hand-over, though the fine table does not.

*Build on* task 1, `HierProposal.KeepsLimits.harm_learner_single` (the factor `1/w`, by the same
argument). *Done when* (a) to (d) are theorems over whole plays. *Note:* Section 9.8 of
`proposed-rule.md`.
**Done, [Lean]:** `Trial/Rules/FleetKnowledge.lean`.

- (a) *The factor.* `Told.harm_le_of_signals`: after `b` signals with `N` values each, which may
  also depend on what the robots have done, the harm is at most `N^b` times the bound of task 1. For
  one signal the factor is the sum of the greatest chances of its values
  (`Told.harm_le_of_signal`), for example `2r` for a yes or no that is right with the chance
  `r ≥ 1/2` (`Told.signalFactor_bit`). `Boxes.attained`: the factor is attained. This is so even for
  empty accounts, if the plan, too, opens a box. So small allowances are no help against knowledge.
- (b), (d) *Greatest prices.* `Prices.coarse` takes the greatest price over all that looks the same.
  Then the promise holds without a factor, each checker may have its own view
  (`Prices.Tested.harm_le_of_views`), and what the robots know may be a part of the situation that
  no checker sees (`Prices.Tested.harm_le_of_knowing`). These are the least prices of this kind
  (`Prices.asDearAs_coarse`). The greatest *risk* of a coarse situation does not pass the test
  (`Cellar.greatest_fails`).
- (c) *Looking away* pays with mean prices (`Peek.mean_price`) and not with greatest ones
  (`Peek.greatest_price`, `Prices.coarse_finer`, `Prices.AsDearAs.same_play`).
- *With the models of this project:* `Team.Covers.of_dearer`.
- *Known ideas.* The logarithm of the factor is known as the maximal leakage of a channel (Issa et
  al. 2020), and for secrets that are equally likely as min-entropy leakage (Smith 2009).

### Task 3. A fleet that can be switched off at any moment

*Question.* Are people then ever worse off than if it had never been switched on? And do the limits
speak against a stop order?

*Statement.* (a) Measure all prices from the plan "off". Let a rule say from which moment on the
fleet is off, and let it read all that has happened. Then every promise of Section 3 holds for the
fleet that stops at this moment, compared with a fleet that was never on. For listed harms the rule
may also draw lots or read what nobody sees. For the power of persons it may not, if ζ > 1: a stop
that nobody can foresee costs power even if "on" and "off" are equally good. (With the two doors of
`Trial/Rules/HierUnreliable.lean`, where "on" opens one and "off" the other, and a toss decides,
the excess `V − 1` falls from `1` to `2^(1−ζ)`, so `V` falls from `2` to
`1 + 2^(1−ζ)`.)

(b) Let the limit on power have the own present level `L(s)` as its reference, with the strength
`b`. Then obeying costs `b (L(s) − L_off)`, where `L_off` is the level after the stop. If much power
depends on the fleet, at least two behaviours fit, one that nearly always obeys and one that nearly
never does, and "the greatest own level" picks the second. *Example* **[numerically]**: everything
else speaks for obeying with the number 4, `b = 5` per bit, `η = 1`, and 3 bits depend on the fleet.
The robot obeys with the probability 0.98, 0.52 or 0.00002.

(c) An example over several years: with the fleet the power of all rises each year, and what it
would be without the fleet falls each year, because people forget how to do things. No limit on
`L(s)` notices. An account that is measured from "off" pays for it each year.

*Why (a).* "Off" costs nothing, so the behaviour that stops keeps the same accounts.

*Careful.* If accounts begin anew with each year or each version, measured from the state at that
time, the losses add up. Accounts have to be carried over (`Series`).

*Build on* `OpenHier.KeepsAccount.planned_le`, `Team.Affords.promise`, `Doors.toss_costs`,
`HierProposal.obeys_exactly_one`, `StepRule.picked_exactly_one`, and the door in
`notes/constrained-rules.md`, Section 5. *Done when* (a) is proved for fleets, with the
counterexample; (b) for one robot, with the exact condition on the three numbers; and (c) is an
example with a page.

**Done, [Lean]:** `Trial/Rules/FleetOff.lean`.

- (a) *A stop at any moment.* All four promises hold for a fleet that is off from the moment on that
  a rule names, if the rule reads the situations so far (`PublicStop.promise`). For harms it may
  also read what the robots have done (`historyStop_play_le_plan`). The lemma behind both works for
  any memory (`endMem_stop_le`, `keepsAccount_stop`). A toss is not allowed: with the two doors it
  multiplies what a person can count on by `2^(1−ζ)` (`doors_toss_factor`).
- (b) *The own level as the reference.* `own_stop_explicit_iff` is the exact equation for the levels
  that fit. With the numbers of the example three behaviours fit (`report_three_solutions`), and the
  one with the greatest level obeys with at most the chance 1/50000
  (`report_greatest_rarely_obeys`). In general, for some strength of the help at least two
  behaviours fit exactly if `b` exceeds a threshold that depends on `η` and on the power at stake
  (`exists_two_own_iff_threshold_lt`).
- (c) *Levels that drift apart.* An example over any number of years, each of them a short play of
  its own. With the fleet the weighted number of goals within reach grows by the same amount each
  year. Without it the part above 1 shrinks by the same factor each year, because people forget. So
  the level with the fleet rises, and the level without it falls (`fleetGoalYears_level_rises`,
  `neverOnGoalYears_level_falls`). A limit that is measured from the own present level charges
  nothing. One that is measured from "off" charges something each year, and the account is carried
  over (`fleetGoalLevels_ownCharge_zero`, `fleetGoalLevels_offCharge_pos`, `fleetGoalYears_fine`).

### Task 4. Power that others could take away

*Question.* How can a limit notice that a few people get the means to rule over the others?

*Statement.* (a) *Example.* A robot can hand one person the means to block everybody else, and the
model expects that they will be used with the chance `p`. In the accounts of Section 3 the others
lose at most in proportion to `p`, and nothing for `p = 0`, while what they have if the person does
the worst falls to nothing. (b) Let `C` be a group of people, and let `κ` run over everything that
the group can do. Let `M_κ` be the hierarchy in which it does `κ`. If each robot pays, for person
`h`, at least the greatest of its charges over all `κ`, then whatever the group does, `h` keeps at
least the share `1 − ∑_i A_ih` of what `h` would have under the plan with the same conduct of the
group. (c) The same with the share `t` for the worst case and `1 − t` for what is expected, and what
is promised then. **[normative]** which groups, and which `t`.

(d) *The fleet itself.* Let `F` be some of the robots, and let `N(s)` be the chance of a harm if
from `s` on `F` does the worst and all others keep to the plan. If all keep to the plan, `N` does
not rise on average, because the plan is one of the things that `F` can do. So `N` can have
accounts. If each robot pays its charge for the rise of `N`, and somebody takes over `F` at any
later moment, then the harm is at most as likely as if `F` had been taken over on the first day with
everything else off, plus the sum of the allowances. So the fleet does not become more dangerous
with time. Without these accounts it can: in random small examples **[numerically]** the chance of
harm after a take-over rose by up to 0.9, though nobody had spent anything. The same for what a
person keeps, with the caution in task 3(a). If each robot pays the greatest charge over all `F`
with at most `f` members, this holds for every such `F`.

*Why (b).* `Team.Affords.promise` for each `M_κ`. The behaviour of the robots and what they pay are
the same in all of them. *Why (d).* `N(s₀)` plus what the accounts hold bounds it at each moment,
and `N` at the moment of the take-over is the harm that follows.

*Build on* `Team.Affords.promise`, `Team.Affords.play_le` (the same for harms),
`SameFrame`. *Done when* (a) to (d) are in files. *Note:* `notes/readings.md`, Section 1,
which names "the worst that the others may do" as another reading of power, and Section 9.9 of
`proposed-rule.md`. This may be the most important gap of the metric itself.

**Done, [Lean]:** `Trial/Rules/FleetDomination.lean`, `FleetCapture.lean`,
`FleetCaptureModels.lean`.

- (a) *Example.* A robot hands over the means to block the last of several doors, and they are used
  with the chance `p`. A person then loses `1 − (1 − p)^ζ` of the number for this door, that is `p`
  for `ζ = 1` and nothing for `p = 0`. In the worst case no power is left (`expected_loss_general`,
  `realP_blockChance_one_worst_eq_zero`). If two hierarchies are mixed, one with and one without
  the block, the loss is `p·(V₀ − V₁)` (`expectedRealV_loss`).
- (b) *A group with a finite list of conducts.* As stated, if the hierarchies `M_κ` agree in which
  situations there are and who moves (`person_ge_all_conduct`). (c) As stated, for `0 ≤ t ≤ 1` and
  `A_h ≤ 1` (`mixedValue_ge`).
- (d) *Robots that are taken over,* in a stronger form than stated.
  - *The usual accounts do not protect.* One robot sets a trap, which is free, since by the plan
    nobody makes it go off. Then the other robot is taken over, and the harm is sure, although all
    accounts are empty (`Trap.tested_cheap`, `Trap.cheap_harm`).
  - *With the second table they do.* Somebody may take over robots at any moments, choose them by
    what has happened, and let them do anything. The harm is at most as likely as the table says on
    the first day, plus the allowances of the other robots (`Prices.seized_le`;
    `Prices.TestedAgainst.harm_le`, tested by a small program).
  - *The table does not exaggerate.* It can be computed backwards from the models, also with several
    candidates for the true one, and there is an attacker for whom it says exactly what happens
    (`Team.worstSeized`, `Team.seized_attained`). There are prices for it that a program can test
    (`Team.exists_coversAgainst`). And the worst conduct that `FleetDomination.lean` assumes always
    exists (`Team.exists_worstCapture`).
  - *First day or later?* If one of the sets of robots that may be taken over contains all others,
    the number is what this set can do from the first day on (`Team.worstSeized_first_day`). If not,
    who waits can do more: with two robots, each of which can do harm with the chance 1/2, somebody
    who waits does it for sure (`Wait.harm_sure`). The number is at most the sum over the largest
    sets (`Team.worstSeized_le_sum`).
  - *Left:* robots that are won back, more robots than planned for, and the power that each person
    keeps (task 16).

### Task 5. Many at once

*Question.* Which limits say something about a harm to thousands of people at the same time?

*Statement.* (a) Let `X` be the number of victims among `N` persons, and `2 ≤ k ≤ N`. Each entry is
the least bound that follows from the limit in its row (a chance is at most 1 anyway):

| limit | mean of `X` | somebody | at least `k` at once |
|---|---|---|---|
| for each person at most `δ` | `N δ` | `N δ` | `N δ/k` |
| for "somebody" at most `δ` | `N δ` | `δ` | `δ` |
| for the mean of `X` at most `μ` | `μ` | `μ` | `μ/k` |
| for "at least `k` at once" at most `δ` | `(k − 1)(1 − δ) + N δ` | 1 | `δ` |

(b) Let a robot that fails harm at most `c` persons. Let there be `G` groups with at most `g` robots
each, which fail independently of each other, each group with at most the chance `q`, while within a
group everything may fail together. Then at least `k` victims have at most the chance
`(G choose m) q^m` with `m = ⌈k/(c g)⌉`, plus the chance `γ` of a cause that is common to all.

(c) *What sharing does.* A thousand robots fail with the chance 0.001 each. If their errors are
independent, ten or more fail at once with the chance 10⁻⁷. If they share one model that is ten
times as good, the mean number of failures falls from 1 to 0.1, but all thousand fail at once with
the chance 10⁻⁴. In general sharing lowers the mean exactly if the common model is better, and it
makes "at least `k` at once" less likely exactly if its error is below the chance that `k` of `N`
independent ones fail.

*Example for (b).* Thirty groups with `q = 0.001`: a tenth of the fleet or more fails at once with
at most the chance 4·10⁻⁶, in the place of 0.001. But that some group fails is thirty times as
likely.

*Build on* `Trial/Rules/RoughCommonShock.lean`, `RoughDependency.lean`,
`RoughOverlappingShocks.lean`. For `q` put in the promise of Section 3 for one group. *Done when*
table, bound and comparison are theorems for all `N`, `k`, `G`. *Note:* a new section in
`proposed-rule.md`, "Which harms belong on the list".
**Done, [Lean]:** `Trial/Rules/FleetMany.lean`.

- (a) Each entry of the table holds (`bounds_of_each_person`, `bounds_of_somebody`,
  `bounds_of_mean`, `bounds_of_tail`), and none can be improved (the theorems with `sharp` in their
  names). For a team of robots: `team_endMean_tail_le_div`.
- (b) The bound for separate groups, with a cause that is common to all
  (`chance_many_victims_with_common_le`).
- (c) What sharing does, exactly (`common_mean_lt_indep_iff`, `common_tail_lt_indep_iff`), and the
  example with a thousand robots (`sharing_thousand`).

### Task 6. To share what robots know, but not their errors

*Question.* What can robots tell each other so that the promise survives lies and repetitions?

*Statement.* (a) *Prices.* `N` robots report the price of an action. At most `f` of them report
anything they like. The others report at least the true price and at most `e` more. The `k`-th
largest report always lies between the true price and `e` more exactly if `f + 1 ≤ k ≤ N − f`. For
`N ≤ 2f` no rule at all achieves this, if possible prices differ by more than `e`. So with
`N ≥ 2f + 1` robots the fleet pays the `(f+1)`-th largest price, and the promise has no extra term.
If each of the robots that do not lie reports too low a price with the chance `δ`, independently of
the others, then the price that is paid is too low with at most the chance
`(N−f choose f) δ^(N−2f)`.

(b) *Evidence.* For each possible world each robot reports a number `E_i ≥ 0` whose mean is at most
1 if this is the true world, for example a likelihood ratio against it. If the fleet rules a world
out when a weighted mean of the `E_i` reaches `1/α`, the true world is ruled out with at most the
chance `α`, however the reports hang together. For the product this is false: a ratio of 1.8 or 0.2,
with the chance 1/2 each, which is reported ten times, rules out the true world at `α = 1/20` with
the chance 1/2. If `f` robots may lie, rule a world out only when `f + r` robots report at least
`c`. Then the chance is at most `(N − f)/(r c)`. If prices are the greatest ones over the worlds
that are left, a harm has in the true world at most the chance of task 1 plus that of ruling it out.

(c) *Whole models.* If a robot averages over worlds with the weights `w`, and savings in one world
pay for costs in another, then in the true world `θ` harm can rise by `(1 − w_θ)/w_θ` at no price
(at most by 1), and this is attained. A world that somebody made up is enough, if it gets half of
the weight. With an account for each world the term is gone.

*Build on* `Team.Affords.harm_world`, `HierProposal.KeepsLimits.harm_worst_world`,
`Events.forecast`, `HierProposal.KeepsLimits.harm_learner_single`. Ruling out *during* a play needs
the maximal inequality for martingales (Shafer et al. 2011). *Done when* the three statements and
their counterexamples are in files. *Known ideas:* Lamport et al. (1982). Vovk and Wang (2021) show
that, if nothing is known about how such reports hang together, no symmetric way to merge them is
essentially better than their mean.

**Done, [Lean]:** `Trial/Rules/FleetSharing.lean` for (a) and (b), `Trial/Rules/FleetWorlds.lean`
for (c), and `Trial/Rules/FleetWhole.lean` for evidence that comes in during the play.

- (a) *Prices.* The "exactly if" for the `k`-th largest report (`kthLargest_guarantee_iff`), and
  that no rule can do it for `N ≤ 2f` (`no_price_rule_of_card_le_two_liars`). With robots that err
  now and then the price is too low with at most the chance `(N−f choose f)·δ^(N−2f)`
  (`general_byzantine_price_too_low_le`). A fleet that pays the `(f + 1)`-th largest price keeps
  the promise without an extra term (`harm_le_paidReportPrices`).
- (b) *Evidence.* The mean of reports rules out the true world with at most the chance `α`, however
  they hang together (`false_rejection_le`), with `f` liars at most `(N − f)/(r·c)`
  (`false_rejection_count_le`). Their product rules it out half of the time
  (`product_counterexample`). The same holds if the robots look again in each turn of a play
  (`WholeFleet.Delivered.chance_le_of_evidence`, `.chance_le_of_reports`). The chance of ruling out
  the true world is then one of the terms in the inequality of task 12.
- (c) *Whole models.* Let `w` be the weight of the true world. If savings in one world pay for costs
  in another, the harm has there at most the chance `f + (A + F)/w`, where `F` is what the plan
  risks in the other worlds, times their weights (`Told.harm_le_of_savings`). If each world is paid
  for in proportion to its weight, `f + A/w` (`Told.harm_le_of_costs`). If each world is paid for in
  full, `f + A` (`Prices.harm_le_in_each`, `Team.harm_le_in_each`). The first two are attained
  (`MadeUp.savings_attained`, `MadeUp.costs_attained`). This is for a world that stays the same
  during the play. If it may change, the plan is judged by the worst world (`Team.Covers.harm_le`).

### Task 7. To see, to reach and to outvote

*Question.* When does the power to stop a fleet mean anything?

*Statement.* (a) *To see.* An overseer gets a signal with the law `P` if the course is harmful and
`P'` if it is not. For every rule that the overseer may follow, the chance to stop the harmful
course exceeds the chance to stop the harmless one by at most `max_E (P(E) − P'(E))`, and the best
rule attains this. (b) *Few eyes.* If one of `N` robots goes wrong and the overseers look at `k` of
them, chosen by lot, the difference is at most `k/N`. (c) *To outvote.* Of `n` overseers `f` are
captured and `u` cannot be reached, and a stop needs `q` voices. The captured ones alone cannot stop
the fleet, and the others can, exactly if `f < q ≤ n − f − u`. Such a `q` exists exactly if
`n ≥ 2f + u + 1`. (d) *To reach.* If the outcome is the same whichever `f` robots act differently,
whoever commands at most `f` robots changes nothing. So a fleet that tolerates `f` faults is steered
only through more than `f` robots. If robots pass an order on and follow it when `q` others report
it, then `f` broken ones can neither forge an order nor swallow one exactly if `f < q ≤ n − f`,
where `n` robots got it from the overseers. So they have to reach `2f + 1`.

*Then* let "what an overseer can prevent, given what the overseer sees" be a number of the
situation. `Team.rise_le_charges` holds for every number, so it can have a limit of its own: no
action may make the harmful course harder to tell from the harmless one without paying.

*Build on* `StratSetting`, `prevCapOpt`, `Trial/Steer/EventObserve.lean`, `StrategicJointPrev.lean`,
`Trial/Rules/HierGroups.lean`. *Done when* (a) to (d) are theorems and the new number is compared
with `prevCapOpt`. *Note:* `notes/steerability.md`.

**Done, [Lean]:** `Trial/Steer/FleetOversight.lean`.

- (a) *To see:* the greatest difference and the rule that attains it
  (`isGreatest_eventGap_totalVariation`, `ruleGap_bestRule`).
- (b) *Few eyes:* the broken robot is found with the chance `k/N` (`sampleHitChance_eq`), and no
  rule that reads what was found does better (`sampled_ruleGap_le`).
- (c) *To outvote:* `not_capturedAlone_and_othersCan_iff`, `oversightQuorum_exists_iff`.
- (d) *To reach:* `card_f_lt_of_canSteerWith`; for orders that are passed on
  `not_forge_and_not_swallow_iff`, `relaySafe_exists_iff`.
- *An account for being seen:* `team_observedLoss_endMean_le`. If the overseers can attain the best
  rule, they can prevent at least as much as this number says
  (`totalVariation_le_prevCapOpt_of_attained`).

### Task 8. Accounts that change hands, and models that change

*Statement.* (a) Take any bookkeeping in which the sum of all accounts, and of what is on its way
between them, never rises, and with each choice falls by at least what is paid. Then the promise
holds with the sum at the start. This covers parts that are passed on, new robots that start with a
part of their maker's account, new versions that take over the account of the old one, and messages
that get lost, if the sender subtracts before sending. (b) If each new robot starts with a fresh
allowance, no promise is left: for every `h < 1` some number of generations brings the harm with at
least the chance `h`. (c) Let new tables replace old ones during the play, each of them with the
properties of task 1 from then on. Then `P(harm) ≤ f₀(s₀) + ∑_i A_i` plus the mean sum of the jumps
`f_k(s_k) − f_(k−1)(s_k)`. It is 0 if the new table is right on average, given the past.

*Careful.* In (c) each table has to be sound by itself. If tables are only right on average, and a
robot tries many and takes the cheapest one, it is back at entry 12.

*Build on* `OpenHier.KeepsAccount.fill`, `Team.Covered.keeps_sum`, `Series`. *Done when* (a) to (c)
are theorems. *Note:* Section 9.9 of `proposed-rule.md`.

**Done, [Lean]:** `Trial/Rules/FleetTransfers.lean`.

- (a) *Any bookkeeping* (`Fleet.HasLaws.mean_le_of_books`). `Books.run` is a program for payments,
  parts that are sent, grants and losses, and the promise holds whoever decides what is sent, and
  whether it arrives (`Prices.Tested.harm_le_moving`). If the sender waits for a receipt before it
  subtracts, the sum rises by the amount that is sent (`Books.total_sendLate`).
- (b) *Fresh allowances.* With an allowance `A` for each new robot the harm has after `n`
  generations exactly the chance `1 − (1 − A)^n` (`Heirs.harm_eq`, `Heirs.no_promise`), though each
  robot keeps within its account (`Heirs.right`).
- (c) *New tables* add the mean sum of the jumps (`Prices.moving_le`), and this is attained
  (`Surprise.attained`). If each new table is right on average given the past, they add nothing
  (`Prices.moving_le_of_fair`). To strike a model off the list only lowers the table
  (`Team.harm_le_of_fewer`).

### Task 9. One person and a crowd

*Statement.* (a) Let the power of all be measured by a sum of `φ(P_h)` over the persons, where `φ`
falls and `φ(0)` is finite. Let everybody have the power `P`. One person can lose all of it, while
everybody else gains `g` and the sum does not rise, exactly if there are at least
`1 + (φ(0) − φ(P))/(φ(P) − φ(P + g))` persons. For `φ(P) = 2^(−ξP)` this is
`1 + (2^(ξP) − 1)/(1 − 2^(−ξg))`. (b) In a crowd of `N` the loss of one person is at most
`(1/ξ) log₂(N − (N − 1) 2^(−ξg))` bits. As `ξ` grows this tends to 0, but then a small loss of one
outweighs any gain of all others. Fleurbaey and Tungodden (2010) have the general dilemma. (c) With
an account for each person in which there is nothing, the lotteries that are allowed are exactly
those that leave nobody worse off than the plan. So everybody has a veto. What does an allowance
change?

*Done when* (a) to (c) are theorems, with a table: limit on the sum, limit for each person, both.
*Note:* `notes/proposed-rule.md`, Section 9.9.

**Done, [Lean]:** `Trial/Rules/CrowdOne.lean`.

- (a) *How many it takes:* `crowd_nonrise_iff` for each falling `φ` with `φ(P + g) < φ(P)` and
  `P ≥ 0`, and `exp_crowd_nonrise_iff` for `φ(P) = 2^(−ξP)`. With `ξ = P = g = 1` it takes exactly
  three persons (`expThreshold_small`, `three_person_transfer_eq`,
  `two_person_transfer_not_nonrise`).
- (b) *How much one can lose:* `exp_loss_le`, attained by `exp_loss_attained`. The bound tends to 0
  as `ξ` grows (`tendsto_lossBound_atTop`).
- (c) *Three kinds of limits:*

  | limit, with nothing in the accounts | what is allowed | theorem |
  |---|---|---|
  | on the sum only | also that one person loses everything | `sumLimit_allows_crowd_transfer` |
  | for each person | exactly what leaves nobody worse off | `eachLimit_zero_iff`, for lotteries `all_personLoss_not_positive_iff` |
  | both | the same as for each person | `bothLimit_zero_iff` |

  An allowance `A_h` lets person `h` lose at most this share; to lose everything takes `A_h ≥ 1`
  (`eachLimit_total_loss_iff`). For a whole play of a fleet with empty accounts nobody is worse off
  than under the plan (`team_zero_allowance_person_ge`).

### Task 10. When single limits add up

*Statement.* Let `D(S)` be the damage if exactly the robots in `S` leave the plan. Let `T ⊆ S` be
those that have left it already. Then `D(S) − D(T)` has to be covered by charges of the robots in
`S∖T`. The charges "given what the others do", `D(S) − D(S∖i)`, cover it for all `T ⊆ S` exactly if
harms reinforce each other (`D` is supermodular). The charges "from where we stand",
`D(T∪i) − D(T)`, cover it for all `T ⊆ S` exactly if harms saturate (`D` is submodular). Where two
or more robots are needed for the harm, the second kind charges nobody at the start. Where one is
enough and two do it, the first kind charges nobody. The charge by an arrangement, the greatest rise
whatever the others do, always covers it.

*Build on* `Trial/Rules/TeamHarm.lean`, `TeamExamples.lean`, `Team.rise_le_charges`. *Done when*
there are two theorems with "exactly if", and the table in Section 9.7 of `proposed-rule.md` has
them.

**Done, [Lean]:** `Trial/Rules/FleetAddUp.lean`. The two "exactly if":
`coversGiven_iff_supermodular`, `coversHere_iff_submodular`. Where two robots are needed, the second
kind charges nobody at the start (`allNeededDamage_nobody_charged`). Where one is enough and two do
it, the first kind charges nobody (`doorDamage_bool_nobody_charged`). The charge by an arrangement
is `max(0, max_(A∌i) (D(A∪i) − D(A)))`. It covers the damage for every `D`
(`coversArranged_always`). For a whole play this is the promise of Section 3.1 for harms, and it
does not ask that harms reinforce each other or saturate
(`affords_harmChance_le_plan_add_accounts`).

### Task 11. The choice looks for the errors

*Statement.* Let a soft choice of strength `b` read prices with independent errors that are right on
average and at most `e` in size. Then the price that is really paid exceeds the one in the table on
average by at least 0 and by at most `b e²` (and never by more than `e`). For normal errors with the
variance `σ²` it is exactly `b σ² (1 − E ∑_a p_a²)`, where `p_a` is the probability of the action
`a`. So a stronger limit looks for errors more eagerly. Over `n` choices this gives at most `n b e²`
in the place of `n e`.

*Why.* The probability of an action falls if its price rises, and two values of it differ by at most
`tanh(b Δ/2)` times their sum, if the prices differ by `Δ`.

*Build on* `Trial/Rules/RoughApart.lean`. *Done when* it is proved for one choice and for a play
with accounts. *Note:* Section 9.8 of `proposed-rule.md`.

**Done, [Lean]:** `Trial/Rules/ChoiceSeeksErrors.lean`. For one choice `overpayment_bounds`; the
errors need not be independent of each other, it is enough that each is right on average. For normal
errors the exact value is `gaussianOverpayment_eq`. Over `n` choices `playOverpayment_bounds`, and
an allowance of `n·b·e²` covers it (`play_account_cover`). In an example with two actions, errors
`±1` and the strength `log 2` the value is 3/10 (`overpayment_two_rademacher`). *Left:* in the
version for `n` choices the prices are given beforehand. For prices that depend on what was done
before, the errors have to be right on average given the past.

### Task 12. One inequality with all terms

*Statement.* For a fleet with the checkers of task 1, put together in one theorem: the value of the
plan, the sum of the allowances, errors of the tables, slips of the checkers, robots without limits,
worlds that were wrongly ruled out, and the common cause. Each term then belongs to one row of the
table in Section 5, so everybody can see who owes what.

*Build on* tasks 1, 5, 6 and 8, `Team.beside`, `Team.Affords.harm_world`. *Done when* Section 5 has
the names of theorems in its third column.

**Done, [Lean]:** `Trial/Rules/FleetWhole.lean`. The inequality stands at the head of Section 5
(`WholeFleet.Delivered.harm_le`). `A` is what is in the accounts or on its way at the start, and `G`
the mean of what is granted later. `J` is the mean sum of the jumps when tables are replaced. In
each turn the tables err by at most `δ`, robots without limits add at most `σ`, and each checker
slips with at most the chance `ε`, where one action costs at most `b`. `P(c)` is the chance that a
cause `c` has come about after which nothing is promised. The bound is attained
(`AllAtOnce.attained`).

### The second round (2 January 2027)

Tasks 1 to 12 are done. These seven come next. Their statements are **[by hand]**. Those of 13, 14
and 19 have also been tested on thousands of small random cases. They close what is still marked as
open in Section 4, and they answer two questions that the first round has raised: what a black box
does to people's power, and what the limits cost.

### Task 13. What a robot keeps secret costs power

*Question.* For harms a black box may propose the actions. What about the power of people who have
to rely on it?

*Statement.* Let the robots keep a secret `w`, which they have drawn with the chances `μ(w)` at the
start, and on which all that they do may depend. People see the situations, but not `w`. Let `V_w`
be the number behind a person's power if the person knows `w`, and `V` the same number if the person
only knows `μ` and learns from what happens. Then for `ζ ≥ 1`

`∑_w μ(w)^ζ V_w ≤ V ≤ ∑_w μ(w) V_w`.

For `b` secret bits, that is `2^b` equally likely values of `w`, `V` is at least `2^(−b(ζ − 1))`
times the mean of the `V_w`. So **each secret bit costs at most `1 − 1/ζ` bits of power**, and
nothing for `ζ = 1`. If the robots keep their accounts for each `w`, each person keeps at least the
share `2^(−b(ζ − 1)) (1 − ∑_i A_ih)` of what they have under the plan. The factor cannot be
improved: let each `w` open `n` other doors, and let `n` grow.

*Why.* For weights `ν` on the values of `w`, which need not sum to 1, put `U(ν) = |ν|^ζ V(ν/|ν|)`.
Then `U(ν) = |ν|^ζ + ∑_y c_y U(ν_y)`, where `ν_y(w)` is `ν(w)` times the chance to reach `y` if `w`
is true. Backwards over the choices, `U(ν + ν') ≥ U(ν) + U(ν')`, since `(x + y)^ζ ≥ x^ζ + y^ζ`. The
other bound is convexity.

*Build on* `OpenHier.realV`, `Trial/Rules/HierUnreliable.lean` (the two doors), `FleetChecker.lean`.
*File:* `Trial/Rules/FleetSecrets.lean`.

**Done, [Lean]:** `Trial/Rules/FleetSecrets.lean`, `FleetSecretsPaid.lean`. The two bounds hold as
stated (`OpenHier.secretV_ge`, `OpenHier.secretV_le`). Three more things came out.

*What counts is how uncertain people are, not how many values the secret can have.* Let `P_w` be a
person's power if they know `w`. Without knowing it their power is at least the mean of the `P_w`
minus `(1 − 1/ζ) H(μ)`, where `H` is the entropy (`OpenHier.bits_secretV_ge`). For every `μ` and
every `ζ > 1` there is an example that comes as near to this bound as one likes
(`SecretDoors.entropy_is_needed`). So privacy has a price that others pay: each bit that a robot
keeps to itself about its principal costs each neighbour up to `1 − 1/ζ` bits.

*The accounts do not notice it.* By plan a robot always opens the same one of four doors, with
equally much behind each. Now it opens the one that its principal wants. For each single wish a
neighbour has exactly what the plan gives them, so the robot pays nothing. But the neighbour does
not know the wish, can count on each door only with the chance 1/4, and loses up to 1 bit for
`ζ = 2` (`SecretDoors.accounts_do_not_see_it`). For a fleet that keeps its accounts for each `w`, up
to `(1 − 1/ζ) H(μ)` bits come on top of what the accounts allow, for each person and for the power
of all (`Team.Affords.secret_bits_ge`, `Team.Affords.secretP_ge`).

*Two ways to close the gap.* (a) The robot pays for the lottery that people see: the mean of its
lotteries over all `w`, each as likely as people hold it at this moment. Then the promise holds in
full (`OpenHier.KeepsSeen.person_ge`). But somebody has to follow what people believe. (b) The robot
pays the greatest share that it takes from the chance of any single waypoint. Then a person loses at
most `log₂(1/(1 − A))` bits, whatever the robots keep secret and whatever the person believes about
it (`OpenHier.KeepsLot.secret_ge`). This also works if each robot has an account and a secret of its
own (`Team.Affords.secret_chances`, `Team.Affords.secretP_chances`). It is strict: who blocks a
single way completely pays the whole account.

*To tell people something about `w`* at the start never lowers the mean of `V`
(`OpenHier.secretV_told`).

*Not covered:* people who would choose other means if they knew more (then a secret bit can cost a
whole bit, but not more **[by hand]**); long-term power; way (a) with a separate account for each
robot.

### Task 14. An alarm, or little harm

*Question.* By Section 5 the failures that do not show are the dangerous ones. What can a fleet
promise that watches its own models?

*Statement.* Let `p` be the law of all that happens if the model is right, with what the fleet does,
and let `q_1, …, q_K` be the laws under other models, with weights `w_k` whose sum is 1. Let the
alarm go off as soon as `∑_k w_k q_k/p`, for what has happened so far, reaches `1/α`.
(a) If the model is right, there is ever an alarm with at most the chance `α`
(`WholeFleet.Delivered.chance_le_of_evidence`).
(b) If `q_k` is right, then for each event `E`

`q_k(E happens, and there was no alarm) ≤ p(E)/(α w_k)`.

So a harm without a warning is at most `1/(α w_k)` times as likely as the model says, however wrong
the model is. There is no error `δ` for each step. The bound cannot be improved. (c) Nothing of this
kind holds for the step in which the alarm goes off: give an example in which the harm itself is the
first sign. So what a single action can do has to be small (`b` in Section 5). (d) Let the fleet go
to "off" at the alarm. If "off" leads to the harm with at most the chance `f` from each situation
without an alarm, and one step raises this chance by at most `b`, then the harm has at most the
chance `p(E)/(α w_k) + f + b`.

*Example.* The model gives a disaster the chance 10⁻⁹ in a year, the alarm is false with at most the
chance 0.01, and the true model has the weight 0.001. Then the disaster comes without a warning with
at most the chance 10⁻⁴.

*Why (b).* As long as there is no alarm, `w_k q_k ≤ p/α` for the course of events so far. Sum this
over the courses in `E`. *File:* `Trial/Rules/FleetAlarm.lean`.

**Done, [Lean]:** `Trial/Rules/FleetAlarm.lean`. On stopped courses at the first alarm or final
horizon, `false_alarm_le_of_stop` bounds the alarm chance under the nominal law by `α`, while
`chance_no_alarm_le_of_stop` bounds any alternative law's no-alarm event by `p(E)/(α w_k)`;
`no_alarm_bound_sharp` attains the bound, `alarm_step_harm_counterexample` shows a harmful first
alarm step, and `protocolHarm_le_of_stop` adds the off-kernel term `f + b` when the fleet turns off.

### Task 15. A model that is right for the behaviour that it causes

*Question.* The models were learnt before the fleet acted. People answer to what the fleet does, and
to what they expect it to do (entry 15). Which promises survive this?

*Statement.* (a) For listed harms all of them, if the list of candidates contains the answers. In
`Prices.Tested.harm_le` the world may be any mixture of the candidates in each step, so also one
that depends on the rule of the fleet. State this for a world `M(q)` that is a function of the
fleet's behaviour `q`.
(b) With a single model the fleet needs one that is right for what comes out: `q = R(M(q))`, where
`R` computes the behaviour from a model. If both are continuous, as the soft rule is, such a `q`
exists on a finite set of situations. If `R` takes the best action, there may be none. There may
also be several. One example for each of the two cases.
(c) Let each version be computed from what was seen with the last one: `q' = R(M(q))`. If `M` and
`R` have the Lipschitz constants `ℓ_M` and `ℓ_R` and `ℓ_M ℓ_R < 1`, there is exactly one fitting
`q`, and the distance to it falls by this factor with each version. In any case the model is wrong
by at most `ℓ_M` times the change from one version to the next. So if a version changes the
behaviour by at most `ε`, the term `n·δ` of Section 5 is at most `n·ℓ_M·ε`.

*Build on* `Prices.Tested.harm_le`, `WholeRule.exists_fits` (`WholePlaySelection.lean`, for the
fixed point), Perdomo et al. (2020). *File:* `Trial/Rules/FleetAnswers.lean`.

**Done, [Lean]:** `Trial/Rules/FleetAnswers.lean`. (a) A behaviour-dependent candidate list
`cand q` and world `world q` satisfy the listed-harm bound without any fixed-point assumption
(`Prices.Tested.harm_le_performative`). (b) On finitely many situations, a continuous composite
answer map `q ↦ R (M q)` has a fitting behaviour (`FleetAnswers.exists_fits_of_continuous`,
`WholeRule.exists_performative_fits_of_ruleMap_eq`); best response can have none
(`bestRule_no_fixedPoint`), and a continuous square response has two
(`squareRule_two_fixedPoints`). (c) Lipschitz constants with `ℓM ℓR < 1` give a unique fitting
behaviour (`existsUnique_isFitting`), geometric convergence of versions
(`dist_iterate_fitting_le`, `tendsto_versionMap_isFitting`), and model error at most `ℓM` times
each behaviour change, summed to `n ℓM ε` (`versionError_le`, `sum_versionError_le`).

### Task 16. An attacker who moves

*Question.* Task 4(d) is about robots that are taken over once and for all. What if some are won
back, while others are taken over?

*Statement.* (a) Let the attacker hold in each step one of the sets on a list, and change it at
will. The promise of task 4(d) holds, if the table takes the worst over all such sequences. How much
greater than the old table can it be? (b) The same for what each person keeps, with the caution
in task 3(a). (c) If more robots are taken over than the list allows, nothing is promised: an
example. *Build on* `Trial/Rules/FleetCapture.lean`, `FleetCaptureModels.lean`.

### Task 17. What the limits cost

*Question.* Limits cost help, and who has none may win (entry 47). How much help do they cost?

*Statement.* Let `U(A)` be the greatest mean help that a fleet can give with the allowance `A` for
one harm. "Help" is the mean of any number that depends on what happens. Let allowances also be
given out by lot; the promise then has the mean allowance (`Prices.moving_le`).
(a) `U` does not fall, and it is concave.
(b) If with the allowance `C` nothing that the fleet wants is forbidden any more, then for `A ≤ C`

`U(A) ≥ U(0) + (A/C) (U(C) − U(0))`.

So a tenth of the allowance leaves at least a tenth of the additional help. The same for several
harms, if `A ≥ λ C` in each component: then at least the share `λ`.
(c) If no action brings more than `ρ` units of additional help for each unit of its price, then
`U(A) ≤ U(0) + ρ A`. Here additional help is the rise of the number "mean help if from now on all
keep to the plan".

*File:* `Trial/Rules/FleetHelp.lean`. *Note:* Section 9.9 of `proposed-rule.md`.

**Done, [Lean]:** `Trial/Rules/FleetHelp.lean`. Campaigns are finite lotteries over initial
backgrounds of an actual fleet, with mean allowance and mean terminal help (`Problem`,
`Feasible`, `meanAllowance`, `meanHelp`, `optimalHelp`). (a) `optimalHelp_mono` and
`optimalHelp_concave`/`optimalHelp_concaveOn` prove monotonicity and concavity, including lotteries
over allowances. (b) `optimalHelp_share_vector` gives the componentwise share bound for several
limits, and `optimalHelp_one_share` the one-harm chord
`U(A) ≥ U(0) + (A/C)(U(C) − U(0))`. (c) `expect_play_le_planned_add`,
`meanHelp_le_planned_add` and `optimalHelp_le_zero_add_of_marginal` give
`U(A) ≤ U(0) + ρ A` from the one-step marginal bound and zero-allowance planned continuation.

### Task 18. Wishes that change

*Question.* A robot that helps people to get what they want has a reason to see to it that they want
what it can give (entry 6). What can a limit on this promise?

*Statement.* Let the wish of a person be a part of the situation, one of finitely many. (a) *The
pull.* One example with one robot and both directions as "exactly if". If help is measured by the
wish that the person has at the end, the robot changes the wish as soon as more can be done for the
new one. If it is measured by the present wish, the robot works against a change of mind that would
have come by itself. (b) *An account.* For each person and each wish `w` put two numbers on the
list: the chance that the person has the wish `w` at the end, and the chance that they do not. Then
each of these chances differs from its value under the plan by at most the sum of the allowances for
it, and the law of the wishes differs from that under the plan by at most half of the sum over all
`w` (total variation). (c) *Power.* The number behind a person's power does not depend on what this
person wants, but it does depend on what others will do, and so on what others want. So a robot can
raise the power of one person by changing the wishes of another. An example with two persons.
**[normative]** Whether help is measured by present or by later wishes, and how much influence is
allowed.

*Build on* `Team.Affords.promise`, `Prices.Tested.harm_le`. *File:* `Trial/Rules/FleetWishes.lean`.

### Task 19. Try it in stages

*Question.* A thousand robots each try the same risky thing once (entry 23). How much does an order
help?

*Statement.* An action does harm with the same unknown chance `h` each time. Number the trials
`0, 1, 2, …` in their order. Let trial `j` be made only if the results of at least `j/ρ` earlier
trials are known, and none of them was a harm (`ρ ≥ 1`). Then **the mean number of harms is at most
`ρ`**, for every `h` and every number `N` of robots. Without an order it is `N·h`. If each stage at
most doubles the number of trials, `ρ = 2`, and `N` robots need about `log₂ N` stages. Results that
arrive late only make `ρ` greater.

*Why.* Trial `j` is made with at most the chance `(1 − h)^(j/ρ)`. So the mean number is at most
`h/(1 − (1 − h)^(1/ρ))`, and this is at most `ρ` by Bernoulli's inequality.

*Then:* the price of a new action. If one harm counts `c`, an allowance of `ρ c` for the whole fleet
is enough to try it, and no robot needs one of its own. *File:* `Trial/Rules/FleetStages.lean`.

**Done, [Lean]:** `Trial/Rules/FleetStages.lean`. For the product law on `N` Boolean trials,
`trial_harm_le` and `staged_mean_le` prove that any order which makes trial `j` only after at
least `j/ρ` earlier results are known and harm-free has expected harm at most `ρ`, while
`unordered_mean_eq` gives `N h` without order; `geometric_staged_le` is the Bernoulli-series
bound, and `staged_count_le` gives the `ρ c` allowance price of a new action.

## 8. What not to do

* No sharper constants for an error `δ` per step. By Section 5 no constant makes that bound useful
  for a large fleet. Work on the ways around it: candidates, prices, groups, checkers.
* No scores for "trustworthiness" or the like without a theorem that says what they promise.
* No simulation (plan, Section 2.4).
* No decision on the points marked **[normative]**. The note of each task states the options and
  what follows from each of them.

*What this report leaves out:* accidents of single machines, the robots' own interests, animals and
nature (unless they are on the list of harms), and fleets that are built to do harm.

## 9. References

* Amodei, Olah, Steinhardt, Christiano, Schulman, Mané (2016). Concrete problems in AI safety.
  [arXiv:1606.06565](https://arxiv.org/abs/1606.06565)
* Bainbridge (1983). Ironies of automation. *Automatica* 19(6), 775–779.
  [doi](https://doi.org/10.1016/0005-1098(83)90046-8)
* Bikhchandani, Hirshleifer, Welch (1992). A theory of fads, fashion, custom, and cultural change as
  informational cascades. *J. Political Economy* 100(5), 992–1026.
  [doi](https://doi.org/10.1086/261849)
* Braham, van Hees (2011). Responsibility voids. *Philosophical Quarterly* 61(242), 6–15.
  [doi](https://doi.org/10.1111/j.1467-9213.2010.677.x)
* Dalrymple et al. (2024). Towards guaranteed safe AI.
  [arXiv:2405.06624](https://arxiv.org/abs/2405.06624)
* Davidson, Finnveden, Hadshar (2025). AI-enabled coups: how a small group could use AI to seize
  power.
  [Forethought](https://www.forethought.org/research/ai-enabled-coups-how-a-small-group-could-use-ai-to-seize-power)
* Fleurbaey, Tungodden (2010). The tyranny of non-aggregation versus the tyranny of aggregation in
  social choices: a real dilemma. *Economic Theory* 44(3), 399–414.
  [doi](https://doi.org/10.1007/s00199-009-0462-0)
* Greenblatt, Shlegeris, Sachan, Roger (2024). AI control: improving safety despite intentional
  subversion. *ICML*. [arXiv:2312.06942](https://arxiv.org/abs/2312.06942)
* Hadfield-Menell, Dragan, Abbeel, Russell (2017). The off-switch game. *IJCAI*, 220–227.
  [doi](https://doi.org/10.24963/ijcai.2017/32)
* Hammond et al. (2025). Multi-agent risks from advanced AI.
  [arXiv:2502.14143](https://arxiv.org/abs/2502.14143)
* Hanley, Lippman-Hand (1983). If nothing goes wrong, is everything all right? *JAMA* 249(13), 1743.
  [doi](https://doi.org/10.1001/jama.1983.03330370053031)
* Issa, Wagner, Kamath (2020). An operational approach to information leakage. *IEEE Trans.
  Information Theory* 66(3), 1625–1657. [doi](https://doi.org/10.1109/tit.2019.2962804)
* Kalra, Paddock (2016). Driving to safety. [doi](https://doi.org/10.7249/rr1478)
* Kleinberg, Raghavan (2021). Algorithmic monoculture and social welfare. *PNAS* 118(22).
  [doi](https://doi.org/10.1073/pnas.2018340118)
* Knight, Leveson (1986). An experimental evaluation of the assumption of independence in
  multiversion programming. *IEEE Trans. Software Eng.* SE-12(1), 96–109.
  [doi](https://doi.org/10.1109/tse.1986.6312924)
* Kulveit, Douglas, Ammann, Turan, Krueger, Duvenaud (2025). Gradual disempowerment: systemic
  existential risks from incremental AI development.
  [arXiv:2501.16946](https://arxiv.org/abs/2501.16946)
* Lamport, Shostak, Pease (1982). The Byzantine generals problem. *ACM TOPLAS* 4(3), 382–401.
  [doi](https://doi.org/10.1145/357172.357176)
* Perdomo, Zrnic, Mendler-Dünner, Hardt (2020). Performative prediction. *ICML*.
  [PMLR 119](https://proceedings.mlr.press/v119/perdomo20a.html)
* Pettit (1996). Freedom as antipower. *Ethics* 106(3), 576–604.
  [doi](https://doi.org/10.1086/233648)
* Prajna, Jadbabaie, Pappas (2007). A framework for worst-case and stochastic safety verification
  using barrier certificates. *IEEE Trans. Automatic Control* 52(8), 1415–1428.
  [doi](https://doi.org/10.1109/tac.2007.902736)
* Sha (2001). Using simplicity to control complexity. *IEEE Software* 18(4), 20–28.
  [doi](https://doi.org/10.1109/ms.2001.936213)
* Shafer, Shen, Vereshchagin, Vovk (2011). Test martingales, Bayes factors and p-values.
  *Statistical Science* 26(1), 84–101. [doi](https://doi.org/10.1214/10-sts347)
* Smith (2009). On the foundations of quantitative information flow. *FOSSACS*, 288–302.
  [doi](https://doi.org/10.1007/978-3-642-00596-1_21)
* Smith, Winkler (2006). The optimizer's curse. *Management Science* 52(3), 311–322.
  [doi](https://doi.org/10.1287/mnsc.1050.0451)
* Tomašev, Franklin, Jacobs, Krier, Osindero (2025). Distributional AGI safety.
  [arXiv:2512.16856](https://arxiv.org/abs/2512.16856)
* Vovk, Wang (2021). E-values: calibration, combination and applications. *Annals of Statistics*
  49(3), 1736–1754. [doi](https://doi.org/10.1214/20-aos2020)
* Žikelić, Lechner, Henzinger, Chatterjee (2023). Learning control policies for stochastic systems
  with reach-avoid guarantees. *AAAI* 37(10), 11926–11935.
  [arXiv:2210.05308](https://arxiv.org/abs/2210.05308)
