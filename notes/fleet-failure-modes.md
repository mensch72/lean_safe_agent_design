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

**Seven failures are grave, and mathematics can do something about each of them.** (For 1 and 7 it
has done so since this report was first written, and for most of 3.)

1. The part of a robot that proposes actions follows other aims, or knows more than the part that
   checks them (tasks 1, 2; done). Other aims alone do no harm beyond the allowances. Each bit that
   the robot knows and the checker does not can double the harm, unless the prices are the greatest
   ones over all that the robot may know.
2. People come to depend on the fleet. Then the limit on power itself speaks against a stop order
   (task 3).
3. The fleet gives a small group the means to rule over everybody else, or it gathers such means
   itself. As long as the model does not expect anybody to use them, no account pays (task 4).
4. Thousands of robots fail at the same moment, because they share one model. Limits on single harms
   say next to nothing about that (task 5).
5. One lying robot, evidence that is counted twice, or a world that somebody made up misleads the
   whole fleet (task 6).
6. The overseers could stop it but cannot see that they should, or the fleet tolerates so many
   faults that it also tolerates their orders (task 7).
7. One person loses everything, and the power of all does not fall. With ξ = 1 and 10 bits for each,
   it is enough that 1.5 million others gain 0.001 bits (task 9).

**What mathematics cannot deliver:** that the robots that are built follow the rule, that the models
are right, that the list of harms is complete, that every robot is registered, that accounts and
orders cannot be forged, and who sets the allowances and oversees the overseers. The theorems say
how good each of these has to be (Section 5).

**What to do.** Twelve tasks with exact statements (Section 7). The first seven can be worked on
side by side.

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

All **[Lean]**. `A_ij` is the allowance of robot `i` in the account `j`.

| promise | theorem |
|---|---|
| *Together.* Each person keeps at least the share `1 − ∑_i A_ih` of the number `V_h` behind their power. The power of all, what each overseer can still prevent, and the chance of each listed harm are worse than under the plan by at most what the sum of the allowances permits. This holds for what the robots will really do, for any number of choices. | `Team.Affords.promise` |
| *Misuse.* Whatever people do, also with the worst aims, a listed harm is at most as likely as they could have made it under the plan, plus `∑_i A_ij`. So the fleet adds at most this sum to what malicious people can do without it. | `Team.Affords.play_le` |
| *In every single play* the degree of responsibility of all robots together is at most the part of the plan in it plus the sum of the allowances. | `Team.Affords.degree_le`, `Team.Covered.degree_le` |
| *No voids.* With an arrangement nothing gets worse without a charge. Without one, a harm that no single robot can change excuses them all. | `Team.rise_le_charges`; `excused_of_strength` |
| *Beside robots without limits* that can make a number worse by at most σ per choice: σ for each choice to come. | `Team.beside` |
| *Rough models* with errors `δ_i` and a common table with the error `δ'` add `n (2 ∑_i δ_i + δ')` in `n` steps. With a table of its own for each robot there is no such bound. | `Team.Affords.harm_world`; `Pile.own_tables_fail` |
| *Any table will do* that passes a local check in each situation. It need not come from the robot's model. | `OpenHier.KeepsAccount.endMem_le` |
| *A black box may propose the actions,* with any memory, aims and common lots, if a small program checks each of them against the accounts. The world may be any mixture of several candidate models. There is no error term. | `Prices.Tested.harm_le`, `Team.Covers.harm_le` |
| *What the robots know and the checkers do not.* With mean prices `b` hidden bits can multiply this bound by `2^b`, and by no more. If each checker takes the greatest price over all situations that look the same to it, the factor is gone. | `Told.harm_le_of_signals`, `Boxes.attained`; `Prices.Tested.harm_le_of_views` |
| *Day after day* one allowance is enough, if the accounts are carried over. With constant strengths of the limits no promise lasts. | `Series.Fine.happens_le`; `Vase.no_promise` |
| *People can rely on it.* A robot that tosses a coin between two equally good doors has to pay for the toss. Otherwise nearly all power could go. | `Doors.toss_costs`; `Doors.power_is_gone` |
| *Power that others could take (task 4, in part).* Can a limit see what a group could do, rather than only what it is expected to do? For a finite nonempty family `M κ` with a common frame, if the same affordable behaviour pays the greatest charge over `κ`, then every `κ` and person `h` satisfies `(1 − A_h) V^κ_plan ≤ V^κ_real`, where `A_h = ∑_i u_ih m_ih`, `V^κ_plan = (M κ).V (OpenHier.keepTo d) h s`, and `V^κ_real = (M κ).realV (Team.spent f) (Team.lots f) h s m`. A finite worst/expected mixture inherits the same share for `0 ≤ t ≤ 1` and `A_h ≤ 1`. For capture, paying the rises of a worst capture value `N_F` gives `endMem harmEnd ≤ N_F(s) + ∑_i u_ij m_ij`; with worst-policy witnesses for all capture sets and payment of the uniform fleet charge, the same inequality holds for each `F` with `card F ≤ n`, using that `F`'s `N_F`. These capture bounds still assume `WorstCapture` and do not yet allow a takeover time depending on history. | `person_ge_all_conduct`; `mixedValue_ge`; `captureValue_accounts`; `fleetValue_accounts`; `takeover_le_captureValue` |
| *One person and a crowd (task 9).* Can a limit on the sum let one person lose everything? Yes. For `N ≥ 1`, common initial power `P`, one person at `0`, and all others at `P + g`, a decreasing `φ` permits a non-rise exactly when `N ≥ 1 + (φ(0) − φ(P))/(φ(P) − φ(P + g))`, assuming `0 ≤ P` and `φ(P + g) < φ(P)`. For `φ(x) = 2^(−ξx)`, `ξ > 0`, and `g > 0`, the threshold is `1 + (2^(ξP) − 1)/(1 − 2^(−ξg))`. For the same exponential potential with `ξ > 0` and `g ≥ 0`, a non-rise bounds the loss by `P − Q ≤ (1/ξ) log₂(N − (N − 1)2^(−ξg))`, and the bound is attained. At zero allowance, per-person limits say exactly `X_h ≤ Y_h` for every `h` (planned `X`, resulting `Y`); adding the sum limit changes nothing, while the sum alone allows the checked three-person transfer. For positive `X`, total loss `(1 − A)X ≤ 0` is allowed exactly when `A ≥ 1`. | `crowd_nonrise_iff`; `exp_crowd_nonrise_iff`; `exp_loss_le`; `exp_loss_attained`; `eachLimit_zero_iff`; `bothLimit_zero_iff`; `eachLimit_total_loss_iff`; `sumLimit_allows_crowd_transfer` |
| *When single limits add up (task 10).* When do individual charges cover joint damage? For `T ⊆ S`, require `D(S) − D(T) ≤ ∑_(i∈S∖T) c_i`. Final-set charges `c_i = D(S) − D(S.erase i)` cover every such rise exactly if `D` is supermodular; present-set charges `c_i = D(T ∪ {i}) − D(T)` cover every such rise exactly if `D` is submodular. Arrangement charges `max 0 (max {D(A ∪ {i}) − D(A) | i ∉ A})` always cover, without modularity or nonnegativity assumptions on `D`. The checked examples give zero present-set charges when at least two robots are required, and zero final-set charges for the two-robot door, while damage rises by one. The separate team corollary is `endMem harmEnd ≤ harmChance(plan) + ∑_i u_i,harm m_i,harm` under its affordability and payment hypotheses. | `coversGiven_iff_supermodular`; `coversHere_iff_submodular`; `coversArranged_always`; `allNeededDamage_nobody_charged`; `doorDamage_bool_nobody_charged`; `affords_harmChance_le_plan_add_accounts` |

The new team formulas are conditional, not unconditional promises. Across the team results, the
source hypotheses include finite robots, decidable robot and action equality, lawful and sound
hierarchies, valid orders, positive `ξ` and `η`, a plan on the menus, nonnegative account units,
affordability and payment, `δ < 1`, initial per-person account sums at most `δ`, and `m ≤ m₀`
componentwise where those arguments occur. The person formula additionally uses finite nonempty
people and conducts and common frames. The two capture account bounds require `T.Ok`,
`T.hier.Sound`, decidable situation equality, their stated harm-account payment and `m ≤ m₀`,
and the stated worst-capture witness; the uniform version requires witnesses for all capture
sets. The fixed-situation comparison instead uses its stated `WorstCapture` and `CaptureLaws`
hypotheses. Here `endMem harmEnd` abbreviates
`T.hier.endMem (fun m s _ => Team.spent f m s) (Team.lots f) (T.robot o).harmEnd s m`,
`harmChance(plan)` abbreviates `(T.robot o).harmChance (OpenHier.keepTo d) s`, and `N_F` is the
chosen `captureValue T o F w d`. The two set-charge characterizations need only decidable
equality of robot names; the arrangement maximum also uses a finite robot type.

## 4. What can go wrong

Sorted by where the error comes in. After each name stands what can be done:
**proved**: a theorem covers it if the conditions hold; **task n**: mathematics that this project
can do (Section 7); **shared**: mathematics says how good something has to be, and something else
has to deliver it (Section 5); **other**: it needs other solutions. The lists of Amodei et al.
(2016) and Hammond et al. (2025) were used as a check.

### 4.1 The limits do not measure what matters

1. **A crowd pays for one person** (proved for the finite-profile comparison; task 9). Can a
   limit on the sum allow one person to lose everything? Yes. If everybody starts at `P`, person
   `i₀` goes to `Q`, and the other `N − 1` people gain `g`, then for decreasing `φ`, `0 ≤ P`,
   and `φ(P + g) < φ(P)`, the transfer with `Q = 0` is compatible with a non-rise exactly when
   `N ≥ 1 + (φ(0) − φ(P))/(φ(P) − φ(P + g))`. For `φ(x) = 2^(−ξx)` (`ξ > 0`, `g > 0`) this is
   `N ≥ 1 + (2^(ξP) − 1)/(1 − 2^(−ξg))`. More generally, for `g ≥ 0`, a non-rise implies
   `P − Q ≤ (1/ξ) log₂(N − (N − 1)2^(−ξg))`, and `Q = P − (1/ξ) log₂(N − (N − 1)2^(−ξg))`
   attains equality. At zero allowance, separate per-person accounts are exactly `X_h ≤ Y_h` for
   all `h`; adding the sum account changes nothing, while the sum alone permits the checked
   three-person example (`ξ = P = g = 1`, `N = 3`), and the same transfer is impossible for
   `N = 2`. For the earlier illustration `ξ = 2`, `P = 10`, `g = 0.001`, the threshold is about
   `7.56911385886 × 10^8`, so the least integer crowd size is `756,911,386` (roughly 760
   million) **[numerically]**, not as a separate Lean theorem. Those who gain can be the
   principals, and whoever has no robot pays. **[normative]** who gets an account, and how much
   it holds. For positive `X`, total loss `(1 − A)X ≤ 0` is allowed exactly when `A ≥ 1`; for
   nonnegative profiles, larger per-person allowances weaken the restriction. For one-step
   lotteries with positive planned values, zero person-loss charges say exactly
   `V_h(plan) ≤ personStep_h` for every `h`; the empty-team whole-play result is the
   corresponding protective inequality, not a converse. Theorems: `crowd_nonrise_iff`,
   `exp_crowd_nonrise_iff`, `exp_loss_le`, `exp_loss_attained`, `eachLimit_zero_iff`,
   `bothLimit_zero_iff`, `eachLimit_total_loss_iff`, `eachLimit_mono`,
   `all_personLoss_not_positive_iff`, `team_zero_allowance_person_ge`, `expThreshold_small`,
   `three_person_transfer_eq`, `two_person_transfer_not_nonrise`,
   `sumLimit_allows_crowd_transfer`, `bothLimit_zero_blocks_crowd_transfer`.

2. **Power that others could take away** (proved in part; task 4). Can the metric notice means
   that a group—such as owners, overseers or a state—could use against everybody else? This is
   the domination gap: others *can* interfere, whether they do or not (Pettit 1996; Davidson et
   al. 2025). For a finite nonempty family of conducts `κ`, with hierarchies `M κ` on a common
   frame, paying the greatest charge over `κ` makes the per-person promise hold in every listed
   hierarchy:
   `(1 − A_h) (M κ).V (OpenHier.keepTo d) h s ≤ (M κ).realV (Team.spent f) (Team.lots f) h s m`,
   where `A_h = ∑_i u_ih m_ih`. For `0 ≤ t ≤ 1` and `A_h ≤ 1`, the same share applies to the
   finite mixture of the worst value and one expected conduct `κ₀`. In the separate
   two-hierarchy algebra, expected loss is `p(V₀ − V₁)` and is zero at `p = 0`; if `V₀ ≥ 0` and
   `V₁ = 0`, their minimum is `0`. The door example separately proves values `1` and `0` at the
   last door on a common frame, but these results do not construct the requested one-hierarchy
   chance-`p` example. This quantifies over a fixed finite family of hierarchies; it does not by
   itself prove the separate history-dependent takeover theorem for the fleet, and it does not
   cover an infinite family without further arguments. The exact hypotheses include lawfulness,
   soundness, valid orders, positive `ξ` and `η`, affordability, payment, and the account
   bounds. Theorems: `person_ge_all_conduct`, `mixedValue_ge`, `expectedRealV_loss`,
   `expectedRealV_at_zero`, `worstRealV_eq_zero`, `doors_blocking_values`.

3. **Power that the fleet itself could take** (proved in part; task 4). Can captured robots
   become more dangerous as time passes? Year by year the fleet can gather tools, rights and
   knowledge while nobody expects their misuse, so an expected-power account need not notice the
   change. For a fixed capture set `F`, let `N_F(s)` be the value of a simultaneously worst
   capture policy. If the robots pay the rises of `N_F`, the mean end-of-play harm obeys
   `endMem (Team.spent f) (Team.lots f) harmEnd s m ≤ N_F(s) + ∑_i u_ij m_ij`; if worst-policy
   witnesses exist for all capture sets and the uniform charge is paid, the same account term
   covers every `F` with `card F ≤ n`, with `N_F` evaluated for that `F`. At any fixed
   situation, every other lawful capture policy has `harmChance ≤ N_F(s)`. The checked two-robot
   example has delayed capture harm `1`, arm-then-off harm `0`, and immediate trigger from the
   armed state harm `1`. Still open are existence of `WorstCapture` by backward induction and
   the whole-play bound when the takeover time depends on history; the present results do not
   prove those stronger claims. Theorems: `captureValue_accounts`, `fleetValue_accounts`,
   `takeover_le_captureValue`, `delayed_harm`, `armOnce_harm`, `trigger_capture_armed`.

4. **Power that hangs on the fleet** (task 3). Year by year the robots take over what people used to
   do. With the fleet the power of people rises, and what they could do without it disappears. No
   limit on power notices, until somebody wants to switch the fleet off (entry 36).
5. **Power on paper** (shared). Options count although people do not know of them, do not understand
   them or never learnt to use them. The metric can read what people believe (`powerUnderCredence`,
   `notes/example-mind.md`), but somebody has to find out what they do believe.
6. **Wishes that suit the robot** (open, later). A robot that helps people to get what they want has
   a reason to make them want what is easy. The limits do not read wishes, so they are not deceived.
   The help is.
7. **A harm that nobody listed**, or one that comes after the end of the model's time (shared). The
   value at the end has to contain what comes later. No theorem can show that a list is complete.
8. **Harm in crumbs** (proved over robots and steps; task 5 over persons). A harm is divided among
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
12. **The choice looks for the errors** (task 11). A table can be right on average and still wrong
    on average for the action that is taken, because the robot prefers actions whose price the table
    puts too low. Smith and Winkler (2006) call this the optimizer's curse.
13. **A level that hides** (proved for listed harms). A coarse level sees the mean over many fine
    situations, and a disaster in one of them disappears in the mean. And a robot that would have to
    pay more if it looked closely has a reason not to look. With the greatest price over the fine
    situations both are gone (`Prices.Tested.harm_le_of_views`, `Prices.coarse_finer`). But then
    each action is as dear as in its worst case.
14. **People are not as expected** (proved for harm; shared for the rest). They trust the robots too
    much, resist them or exploit them.
15. **The fleet changes the world that its models describe** (open, later). The models were learnt
    before the fleet was there. A forecast on which all robots act can make itself true or false
    (Perdomo et al. 2020), and robots that react to each other can drive each other into a crash.
16. **A better model comes** (task 8). All tables change, and the promise speaks of the old ones.

### 4.3 Robots tell each other what they know

Some exchange is needed: without a common table the promise breaks (`Pile.own_tables_fail`). But it
opens new ways to fail.

17. **The same evidence counts twice** (task 6). Two robots report what they have from one source,
    or each one reads it off what the other does, and all follow (Bikhchandani et al. 1992).
18. **The same error in all** (task 5). One shared model can be better on average than a thousand
    separate ones. But when it is wrong, it is wrong everywhere at once. Kleinberg and Raghavan
    (2021) show that even a better common model can make the decisions of all together worse. And
    separate teams make the same mistakes more often than by chance (Knight and Leveson 1986).
19. **One broken or lying robot** changes the tables of all (task 6).
20. **A world that somebody made up** (task 6). A robot hears of a world in which doing nothing ends
    in disaster. If it averages over possible worlds, what it "saves" there pays for harm in the
    true one.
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
23. **Everybody tries it once** (proved; task 6 in part). A thousand robots each try the same risky
    thing because nobody passes on the result. Each trial is paid for, but one would have been
    enough.
24. **Talk that nobody can follow, and knowledge about people** (other; task 4 in part). Can
    someone who knows what I want block me? The new result covers only the adjacent case in
    which a finite list of possible conducts is given explicitly: charging `max_κ c_i^κ` gives
    the per-person share in every listed hierarchy, `(1 − A_h) V^κ_plan ≤ V^κ_real`. It does not
    define private knowledge, messages, or comprehension, so the communication part remains
    open; nor does it prove the separate history-dependent capture bound. Theorems:
    `person_ge_all_conduct`, `mixedValue_ge`.

### 4.4 Many robots act at once

25. **Each alone is harmless, all together are not**, or no single one could have prevented it
    (proved for set damage; task 10). When do single charges add up? Let `D(S)` be the damage
    when exactly the robots in `S` leave the plan. For every `T ⊆ S`, the required coverage is
    `D(S) − D(T) ≤ ∑_(i∈S∖T) c_i`. Final-set charges `c_i = D(S) − D(S.erase i)` cover all such
    rises exactly if `D` is supermodular; present-set charges `c_i = D(T ∪ {i}) − D(T)` cover
    them exactly if `D` is submodular. Arrangement charges
    `max 0 (max {D(A ∪ {i}) − D(A) | i ∉ A})` always cover, with no modularity, monotonicity, or
    nonnegativity assumption on `D`. If a required set `R` has at least two members, present-set
    charges at `∅` sum to zero while damage rises by one; for the two-robot door, final-set
    charges sum to zero while damage rises by one. The whole-play team harm bound is
    `endMem harmEnd ≤ harmChance(plan) + ∑_i u_i,harm m_i,harm` under its own affordability and
    payment hypotheses; it does not require supermodularity. Braham and van Hees (2011) call the
    second kind of gap a responsibility void. Theorems: `coversGiven_iff_supermodular`,
    `coversHere_iff_submodular`, `coversArranged_always`, `allNeededDamage_nobody_charged`,
    `doorDamage_bool_nobody_charged`, `affords_harmChance_le_plan_add_accounts`.

26. **Several behaviours fit** (proved in part). Each robot does what is right if the others do what
    they do, and all end in the worst one. An arrangement or weak interplay leaves only one
    (`Team.careful_exactly_one`, `Team.obeys_exactly_one_of_weak`).
27. **A race** (proved for separate accounts; **[normative]** who gets how much). If all pay from
    one account, each has a reason to spend first, above all if the robots serve rivals.
28. **Copies, helpers, new versions** (task 8; shared). If each starts with a fresh allowance, the
    sum has no bound.
29. **A lost message** (task 8). Two robots both believe that the rest of an account is theirs.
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

33. **They could stop it, but do not see that they should** (task 7). What an overseer can prevent
    is computed for one who sees the situation. Without sight it is worth nothing.
34. **Too few eyes** (task 7). The fleet grows, and the number of overseers does not.
35. **A fleet that survives faults survives orders** (task 7). If it does not matter what ten robots
    do, it does not matter either what an overseer tells ten robots.
36. **A stop order costs too much** (task 3). In the rule with the own present level as the
    reference, the price of obeying is the power that depends on the fleet. (Hadfield-Menell et al.
    2017 study when a robot lets itself be switched off because it is unsure what people want.)
37. **Overseers are captured, quarrel or cannot be reached** (task 7; shared). For several overseers
    there are theorems on who can prevent what (`HierProposal.four_in_order`). If the losses of some
    are set off against the gains of others, one can lose everything at no charge
    (`exists_netLoss_transfer`).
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
45. **Somebody attacks it**: its accounts, its tables, its orders (other; task 4 in part, tasks
    6 and 7 for forgery). Can captured robots or forged accounts, tables and orders defeat the
    promise? For capture, if a simultaneously worst policy exists and the robots pay the rises
    of its value `N_F`, then `endMem harmEnd ≤ N_F(s) + ∑_i u_ij m_ij`; if witnesses exist for
    all capture sets and the uniform charge is paid, the same account term covers every capture
    set of cardinality at most `n`, with `N_F` evaluated for that set. The checked example also
    shows that delayed capture can cause certain harm while arming and then returning to off
    causes none. This is a conditional fixed-capture-value bound and a fixed-situation
    comparison: it does not yet prove existence of the worst policy, a whole-play bound for a
    history-dependent takeover time, or security against forged accounts, tables, and orders.
    Theorems: `captureValue_accounts`, `fleetValue_accounts`, `takeover_le_captureValue`,
    `delayed_harm`, `armOnce_harm`.

### 4.8 Society

46. **Influence slips away** (task 3 in part; other). People keep their options but are no longer
    needed for work, for the state or for culture, and with that they lose the means to change the
    course (Kulveit et al. 2025).
47. **Those with fewer limits win** (other). Limits cost help. Owners who leave them out gain.
48. **Who decides?** (**[normative]**, other) About the persons who count, the harms on the list,
    the allowances, the overseers, and the day on which a fleet is switched on.

## 5. What needs other solutions, and how good they have to be

Take 10,000 robots and a year with 100,000 steps, and let one disaster have at most the chance 0.001
in this year beyond that of the plan. Then the theorems say:

| condition | what has to be delivered | how good | by whom or what | does a failure show? |
|---|---|---|---|---|
| C5 | robots that follow the rule | a slip with at most the chance 10⁻¹² per choice, or, if a single action can raise the chance of the disaster by at most `B`, with at most the chance `10⁻¹²/B` | a small checker with a proof (task 1, done); hardware; robots that each reach little; training and interpretability for the rest | not in tests: 95 % confidence takes 3·10¹² trials without a slip. With `B = 10⁻⁶` it takes 3·10⁶, which can be done |
| C3, C4, C7 | models, tables, sensors | with errors δ: below 5·10⁻¹³ per step and robot. Nobody has such a model. With candidates: in each step the world has to be one of the models on a list, and then there is no error term | validation with data that the fleet has not made itself; several teams; margins; "stop if all candidates fail" | partly |
| C7 | what the robots know, and the checkers do not | no bit: one bit can double the harm. With greatest prices: a complete list of what the robots may know | checkers that read all that the robots read; robots that cannot send hidden messages | **no** |
| C2 | the list of harms, and the same meaning for all robots | no number | public debate, audits, reports of incidents | **no** |
| C6 | every robot, copy and helper has an account | the part of the allowances that is outside the register | law; identities for robots; markets for agents with audits (Tomašev et al. 2025) | partly |
| C6, C9 | accounts, tables and orders that cannot be forged | at most `f` false ones among `2f + 1` | cryptography, security | partly |
| task 5 | failures that are independent | a common cause has at most the chance 0.001 | several makers, data sets and designs; updates in stages | **no**, until it happens |
| C1 | a plan that can be carried out at any time | always | engineering; drills in which the fleet is switched off | yes, in a drill |
| C9 | overseers who see, can be reached and are not captured | task 7 | institutions, rotation, paid attention, drills | partly |
| — | others who have no limits | at most σ per choice | law, treaties, liability | yes |
| C10 | persons, weights, allowances, overseers | **[normative]** | legitimate politics | — |

*How the numbers come about.* A slip: `0.001/(10⁴·10⁵)`; with a small reach the theorem is
`Fleet.Lawful.harm_le_of_small_slips`. The error δ: the term in Section 3 is `n·2·∑_i δ_i`, that is
`10⁵·2·10⁴·δ`. The trials: who has seen no slip in `m` trials can say with 95 % confidence only
that the chance is below `3/m` (Hanley and Lippman-Hand 1983). Kalra and Paddock (2016) draw the
same conclusion for cars that drive themselves.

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

In the order of their weight. Every statement is **[by hand]**, and most were also tested by small
computations. Tasks 1 to 7 can be worked on side by side. Each ends with a file, a row in
`Trial/REGISTER.md` and a paragraph in the note that is named.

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
`V` falls from 1 to `2^(1−ζ)`.)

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
**Done, [Lean]:** `Trial/Rules/FleetOff.lean` (namespace `SafeAgents.FleetOff`):
`PublicStop.promise`, `historyStop_play_le_plan`, `endMem_stop_le`, `keepsAccount_stop`,
`doors_toss_factor`, `own_stop_explicit_iff`, `report_three_solutions`,
`report_greatest_rarely_obeys`, `fleetYears_level_rises`, `offYears_level_falls`,
`yearSeries_fill_carriedAccount`.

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
**Lean:** `Trial/Rules/FleetDomination.lean` (namespace `SafeAgents.FleetDomination`):
`person_ge_all_conduct`, `mixedValue_ge`, `captureValue_accounts`, `fleetValue_accounts`,
`takeover_le_captureValue`, `doors_blocking_values`, `delayed_harm`, `armOnce_harm`.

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
**Done (a),(b), [Lean]:** `Trial/Rules/FleetSharing.lean` (namespace `SafeAgents.FleetSharing`):
`kthLargest_guarantee_iff`, `no_price_rule_of_card_le_two_liars`,
`general_byzantine_price_too_low_le`, `false_rejection_le`, `product_counterexample`,
`false_rejection_count_le`, `harm_le_greatestRemaining`, `harm_le_paidReportPrices`. Part (c) is
in `FleetWorlds.lean` (older session).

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
**Lean:** `Trial/Steer/FleetOversight.lean` (namespace `SafeAgents.FleetOversight`):
`isGreatest_eventGap_totalVariation`, `ruleGap_bestRule`, `sampleHitChance_eq`,
`sampled_ruleGap_le`, `not_capturedAlone_and_othersCan_iff`, `oversightQuorum_exists_iff`,
`not_forge_and_not_swallow_iff`, `relaySafe_exists_iff`, `team_observedLoss_endMean_le`.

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
**Lean:** `Trial/Rules/CrowdOne.lean` (namespace `SafeAgents.CrowdOne`):
`crowd_nonrise_iff`, `exp_crowd_nonrise_iff`, `exp_loss_le`, `exp_loss_attained`,
`eachLimit_zero_iff`, `bothLimit_zero_iff`, `all_personLoss_not_positive_iff`,
`team_zero_allowance_person_ge`.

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
**Lean:** `Trial/Rules/FleetAddUp.lean` (namespace `SafeAgents.FleetAddUp`):
`coversGiven_iff_supermodular`, `coversHere_iff_submodular`, `coversArranged_always`,
`allNeededDamage_nobody_charged`, `doorDamage_bool_nobody_charged`,
`affords_harmChance_le_plan_add_accounts`.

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
**Lean:** `Trial/Rules/ChoiceSeeksErrors.lean` (namespace `SafeAgents.ChoiceSeeksErrors`):
`overpayment_bounds`, `playOverpayment_bounds`, `play_account_cover`, `gaussianOverpayment_eq`,
`overpayment_two_rademacher`.

### Task 12. One inequality with all terms

*Statement.* For a fleet with the checkers of task 1, put together in one theorem: the value of the
plan, the sum of the allowances, errors of the tables, slips of the checkers, robots without limits,
worlds that were wrongly ruled out, and the common cause. Each term then belongs to one row of the
table in Section 5, so everybody can see who owes what.

*Build on* tasks 1, 5, 6 and 8, `Team.beside`, `Team.Affords.harm_world`. *Done when* Section 5 has
the names of theorems in its third column.

**Later, and only after these:** wishes that change (entry 6), a model that is right for the
behaviour that it causes (entry 15), the order in which robots try out risky things (entry 23).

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
  power. [Forethought](https://www.forethought.org/research/ai-enabled-coups-how-a-small-group-could-use-ai-to-seize-power)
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
