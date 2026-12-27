# Settled definitions: what each means, and how to object

25 December 2026, for the steps of waves 11 and 12. Rulings 37 and 117 of `DECISIONS.md` ask for
this list: a new definition that carries meaning is first written in `Trial/` and moves to
`SafeAgents/` when a main theorem needs it; where the rulings, the plan or the source leave one
sensible reading, the main session settles the meaning itself and lists it here. Since ruling 123
(26 December 2026) no definition waits for the user's review; only decisions that lock the project
in are asked.

**How to read it.**

* *Settled* means that the meaning is fixed so that work can go on. It does not mean that an axiom,
  a metric or a rule is adopted (rulings 46 and 109), and nothing here is a recommendation (ruling
  119). A default is a technical device.
* The third column names what stands beside a definition or what it leaves out.
* **An objection to a row reopens it.** Its definition is then changed before anything else is built
  on it, and the theorems that use it are proved again.
* What the definitions behind the main theorems say is told in full sentences, with the other
  versions, in `readings.md`.
* The full text of every definition is its docstring; `NAMES.md` lists the files.

## 1. The robot's decision

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `DecisionRule`, `IsRule` | A rule turns the values of the available actions into probabilities. It gives weight to available actions only, and reads nothing but their values. | A rule that reads more, such as a reference level of long-term power, is not one of these; see the last rows. |
| `uniformTie`, `volumeTie` | How a rule that takes the largest value divides the weight among equal ones: equally, or in proportion to the volumes of the actions. | Both; the tie rule is an argument. |
| `policyFormA`, `policyFormB`, `policyFormC` | Three readings of the paper's soft rule when L is rescaled by `κ`: `π(a) ∝ (E 2^(−L))^(−β)`, `(E 2^(−κL))^(−β/κ)`, `(E 2^(−κL))^(−β)`. | All three, with a verdict table. |
| `certEquiv` | The sure value that counts as equal to an uncertain long-term power: its mean, or `−(1/λ) log₂ E 2^(−λL)`. | Every `λ`, also below 0. |
| (D1) to (D8), (M1) to (M6) | Axioms on rules and on certainty equivalents, among them that `λ` agrees with the recursion of L. | None is required. |
| `Constrained.ChoicePoint`, `Constrained.Par.rule` | What a rule constrained by long-term power reads at one state: for each action the expected long-term power after it and its assistance value, and the long-term power at the state as a function of how the robot chooses there. The rule is that of ruling 90 with the reference level as an argument. | The assistance values are given from outside. |
| `Constrained.own`, `.ownGreatest`, `.ownLeast`, `.powerOnly`, `.softMaxRef`, `.softMeanRef`, `.stateLevel` | Seven versions of the reference level. | Side by side, with a verdict for each axiom; beside them two that read the start state (next row but one). |
| (K1) to (K14) | Axioms on such rules. Three of them compare with "the level at the state"; this is read once as the level that the rule uses and once as the level that people have. | None is required; some exclude each other. |
| `Constrained.Whole`, `.Follows` | A whole Round model with assistance values; a behaviour follows a rule if at every state its choice is one that the rule allows, where the later choices are its own. | The assistance values read the robot's later choices only. |
| `Constrained.startRef`, `.startScale` | Two ways to read the start state: the reference is the long-term power there; or only the scale of the penalty is, `m₀ = max(L(s₀) − L_crit, m_min)`. | Without the lower bound `m_min` a start below `L_crit` gives a negative penalty. |
| (K15), (K16), (K17), `Constrained.kinkRule` | A common summand of all assistance values changes nothing; so does a common shift of all levels, if no action lies above the target, or if none lies below it. | On menus with actions on both sides of the target (K16) and (K17) say nothing. |
| `Constrained.HardPriority`, `.LexPriority`, `.StrictPriority` | Three strengths of "long-term power comes first": actions below the target are not used where some action meets it; the smaller shortfall is more probable; an action that meets the target is more probable than one below it. | Side by side; none is required. |
| (K18), (K19) | A loss against a level that was set earlier counts: of two actions with the same assistance value the one that restores it is more probable. With a strong penalty the expected decline below `min(level at the state, best level)` is small. | (K19) for the level that the rule uses, and for the level that people have. None is required. |
| `Constrained.severalRule`, `.SeveralAxiom` | Several constraints: each has a level after the action, where more is better, and a target; a quantity to be kept low enters with its negative. | |
| `Constrained.OnlyShares`, `.Protects Δ`, `.FinitePenalty`, `.Stays`, `.AssistStays` | The margin is long-term power at the state less `L_crit`, and the level of long-term power after an action is the margin that it leaves; `Δ` is one number for units of assistance and of every other level. | Own units for each constraint: rescale its level. |
| `Constrained.stayFactors`, `.yieldFactors` | Two versions: nothing gives way near `L_crit`, or everything but long-term power does. | Side by side; none is singled out. |
| `Constrained.Whole.laterMean`, `.summed` | The mean of a function of the state after `k` choices, and the expected sum of a number per choice; a play that has ended stays where it is. | |
| `Constrained.staysOf` | The probability that the margin is positive now and after each of the next `k` choices. | Stronger than being positive after `k` choices. |
| `Constrained.Ref` | A reference is a relation between choice points and numbers, since the own version can have several solutions. | A function: then the own version is not a reference. |
| (R6), (R7) | Two readings of a choice in two steps, side by side: a group of actions counts as one action, or as as many as it has. | They exclude each other, together with (R1) to (R4) and (R5′). |
| (R3) | All levels rise by the same number, and `L_crit` stays. | `L_crit` shifts too: then the own versions meet it (`own_shift`). |
| (R22) | A reference may read data of actions that are not available, unless (R22) is asked. | Excluded for all references from the start. |
| `Constrained.StepShift` to `.StepBelow` | Axioms on how a reference that is carried over time moves on, given the old reference and the new present level. | It may read the whole past. |
| `Constrained.ManyPlay`, `.ManyPlay.Keeps` | A play with several constraints: the humans' behaviour is part of the law of the next state; the level of long-term power after an action is the mean of the next margin; some action keeps the margin at every state. | The data of an action may depend on how the robot chooses later. |
| `Constrained.Proposal`, `.Proposal.Ok` | A finite Round model with the robot's belief about the principal at each state, a forecast of the humans for each type of the principal, the present goal and the level that is enough, the overseer and the sets of end states that they may want to prevent, and the harmful end states. The joint law of the model is the mixture of the forecasts under the belief (ruling 89). | Bayes' rule for the belief is not demanded; a state may record the past. |
| `Constrained.Proposal.unprevented` | What the overseer cannot prevent: `∑ (q^(−κ) − 1)` over the sets, where `q` is the greatest probability with which the overseer keeps the play out of the set while the robot follows its rule; a `q` below the floor `ε` counts as `ε`. | The order of ruling 91 that puts sets that cannot be prevented at all first: it is no real number. |
| `Constrained.Proposal.harmLeast`, `.harmGiven` | Two readings of the robot's contribution to a harm, side by side: the rise of the least probability of harm that the robot can still reach; or the excess over the best action now, given the robot's real later choices. | None is singled out. |
| `Constrained.Proposal.Obeys` | The robot takes each action with a probability proportional to `exp` of the score; the score reads the behaviour itself, so this is an equation for the behaviour. | |
| `Constrained.Pick`, `.Proposal.Picked`, `.StepRule.Picked` | With the own levels: at every state, among the choices that solve the rule there with the same later choices, the one that is best by a list of numbers, for example the greatest long-term power, then the least of what the overseer cannot prevent. | A comparison of whole plays. No list is singled out. |
| `Hierarchy.under`, `OpenHier.Consistent` | The hierarchy for a policy that may read the whole situation: each node is named together with the chain of the models above it, and its laws are the means over the robot's action. A policy is consistent if the note's rule, computed in the hierarchy under this policy, gives it back. | A policy that reads the state of the finest model only and is already inside the given laws: there both agree (`OpenHier.consistent_given`). |
| `OpenHier.Steady`, `.CountsOn`, `.LowsOn` | Where situations recur, a policy gives the robot's law in each situation, however often it has come back. The numbers of the metric that belong to it are solutions of the recursions, with `V_h ≥ 1` and `V_L > 0`; the policy is consistent if the note's rule, computed from them, is the policy. | A policy that counts how often a situation has come back. Where plays end both readings of "consistent" agree (`Steady.eq_metric`). |
| `HierProposal.FitsOn`, `.Recurs` | A policy fits the proposed rule on a finite set of situations that a play does not leave if it is the soft choice for the values that belong to this policy. The conditions: time goes on in the moves, in the forecasts and on the way to the present goal, and the weighted numbers of goals are finite. | A contribution to harm that depends on the policy. |
| `HierProposal.canHold`, `StayGame.stay` | The greatest chance that a play, perhaps an endless one, never ends in a given set. A play that never ends has not ended there. | A discounted chance. |
| `OpenHier.SameTime`, `.NoHand` | All moves from a situation take one and the same time, which is not 0. For each human and each waypoint, the discounted chance to reach it with the move is the same for all actions of the robot. | Only that the humans' power is the same under both policies that are compared (`Steady.eq_of_same`). |
| `OpenHier.CutRun` | Plays that are cut off after `n` moves; a hand-over is no move. With `n + 1` moves left the robot follows the rule for the numbers that belong to `n` moves; the numbers at the cut are free, but for their signs. | A cut that counts hand-overs, too, as in `Hierarchy.cut` for the metric alone. |
| `Proposal.AddsUp`, `.LeastFree`, `.FreeFor` | A charge gives a number for each state and action. It adds up if, for every policy, the expected sum of the charges of a play is the expected damage at the end less a number that depends on the start state only. | A charge that reads the robot's policy, as the second reading does. |
| `Proposal.chargeEach`, `.chargeAll`, `.conflictOf` | Several harms, each a set of end states with a strength: the first reading for each harm, added up; or the first reading for the sum of the strengths of the harms that have occurred. The difference of what the robot can reach is the conflict. | A damage in which a second harm adds nothing ("at least one harm"): `Proposal.riseOf` takes any damage at the end states. |
| `Appraisal`, `.mean`, `.worst`, `.help`, `.least`, `.run` | A way to rate a number at the next state before the move: monotone, and a constant added to the number is added to the rating. The three cases are the mean over the prediction, and the greatest and the least mean over what the humans may do. At the robot's own draw the mean is always taken. | A rating of the robot's own draw by its worst result; a rating that looks at several moves at once. |
| `Appraisal.each`, `.all`, `.both`, `.NewHarm`, `.Splits` | Several harms for any such rating: the rise of the least rating for each harm, for the total damage, or the sum of the two. `NewHarm`: whatever raises the least rating of a harm with a positive strength is charged. `Splits`: the ratings of the harms add up after each action. | The greatest of the rises instead of their sum; `NewHarm` only for harms that were impossible before, which is weaker. |
| `Proposal.endIf` | The expected number at the end less all charges, if the humans act in a given way. This way may be random, and it may read the past and the robot's present action. | Humans who do not see the present action (`Proposal.Unseen`): they can bring about at most as much. |
| `Rating.Sound`, `.Adds`, `.SubAdds`, `.SuperAdds` | One rating of the numbers that depend on what comes next, for finitely many cases: monotone, and a constant can be taken out. The other three say how the rating of a sum compares with the sum of the ratings. | Asking for sums only of numbers that rise and fall together, which is weaker; infinitely many cases. |
| `Appraisal.Reading`, `.Between`, `.FewerLower`, `.FewerHigher` | A rating for every list of what the humans may do. It lies between the least and the greatest mean; fewer possibilities are never rated higher, or never lower. | A rating that also reads the robot's prediction, for example a mean of the worst case and the prediction. |
| `Proposal.unpreventedBy`, `.unpreventedAny` | What one overseer cannot prevent alone, if all others act as the model predicts; and, for each cell, what the overseer who can prevent it best cannot prevent. | An overseer who reckons with the worst that the others may do. |
| `Proposal.groupLaws`, `.unpreventedTogether` | The overseers as one player: at each state it lets each of them do as the model predicts, or play an action of its choice. It sees the state, not what others do at the same moment. | Messages between the members, and members who do not follow the plan. |
| `SumsUp`, `Splits`, `OneWay`, `OnlyGreatest`, `SeesEach` | Axioms on the charge for a list of changes, one number for each person; a positive number is a loss. | Charges that are not proportional to the changes, such as a fixed one for each loss. |
| `Proposal.Promise`, `HierProposal.Promise` | Numbers for the chance of one goal that can be handed on: at most 1 where the goal is attained, at most 0 where the play has ended without it, and elsewhere some action, which costs little on the other parts of the rule, gives the level on average. | A promise that may read the past of the play; a promise for each of several goals. |
| `Proposal.bestChance`, `HierProposal.bestAttain` | The best chance of the goal if the robot takes only listed actions; the humans behave as in the model. | The best chance over all actions of the menu (the list may be the menu). |
| `Luck`, `HandOn` | Finitely many branches with probabilities and the best chance left in each; a rule gives a level for each branch from the lot and the level before it. | A rule that also reads what was promised earlier in the play. |
| `AsGood`, `SeveralAxiom.HoldsExact` | For a level that is to be met: at least as near to the target, on the same side of it. Nothing compares a level below the target with one above it. | Nearness on both sides measured by one distance: then too little and too much would count alike. |
| `Proposal.Unseen`, `HierProposal.Unseen` | People do not see what the robot does at the same moment: their law does not depend on its present action. They may know all that happened before. | People who see the present action first (`Proposal.worstHarm`, `HierProposal.canPreventSeen`). |
| `Proposal.hiddenHarm`, `.harmPast`, `.lotCharge` | The value, computed backwards, of the zero-sum game in which the robot draws lots and people do not see the result; the chance of harm if the policy, too, may read the past; the charge for the lots of one state. | `Proposal.worstHarm`: people see the action. |
| `HierProposal.OrdersOk`, `.prevents`, `Proposal.steeredBy` | The forecasts for moves under an order are probabilities that lead on; the chance that the play ends outside a set if the overseer behaves in a given way; people who follow the overseer's way of giving orders. | Orders are obeyed. |
| `ClassOrder`, `bestClassRule` | The possible data are ordered in classes, where any two can be compared; the rule takes only the actions of the best class present, in proportion to fixed weights. | One class only: Luce's rule. |
| `ReadsOwn`, `lotteryRule` | One function gives the probability of an action from the probabilities that the rules of the single persons give this action, the same for all menus and actions. The lot is drawn afresh at every choice. | A lot that is drawn once for the whole play (`Course.lotOnce`). |
| `Course`, `Course.alone` | A play is a finite tree of choices of the robot and of events with known probabilities; what the persons do is among the events. Only the end has a value. The robot that serves one person chooses softly in each choice, by the mean value of the end given how it goes on. | Values on the way; people who react to what the robot will do. |
| `Course.lotOnce`, `Course.lotEach` | One lot decides for the whole play, or a new one in every choice. In the second case an action is worth what really follows, with the later lots. | A new lot in every choice, but values as if the robot would go on for this person alone. |
| `Course.LooksAhead` | What the robot does in the rest of a play is what it would do if the rest were the whole play. | Behaviour that may read what has been done before. |
| `Course.ShareOfPlay` | Of what person `i` would get if served alone in the whole play, above a lower bound of the person's values, `i` gets at least the share `w_i`. | Shares of what the robot could do at best for `i`; shares in each choice taken alone. |
| `Course.ReadsAlone`, `.ReadsAloneNow` | One function gives the probability of each event at the end, or of each action in a choice, from the probabilities if the robot served each person alone. The function is the same for all plays, reports and events. | A function that may differ from play to play. |
| `Unanimous`, `SayCounts`, `Course.UnanimousOnPlay`, `.SayCountsOnPlay` | Agreement means that the robot would do the same for each person alone. The report of a person counts for the weight times what it would change if the person was served alone, separately for each action or event. | Agreement on what is best only; a limit on the sum of the changes over all actions. |
| `Course.turns`, `Course.tour` | A schedule names the person for each choice of the robot, and a lot decides between schedules before the play. In each choice the robot chooses softly as if it served this person alone from now on. | Schedules that react to what happens in the play (with a record of what each person has got: next row); choices that take the later turns of others into account. |
| `Ledger.Offer`, `Ledger.due`, `Ledger.got` | A play is a row of choices, each with a lot over the actions and with what each action gives each person. What is due is the mean of the lots in the choices that really come about; the offers may depend on what has happened. | Shares of what the robot would reach if it served a person alone from the start (`Course.ShareOfPlay`); plays in which a value is known only at the end. |
| `Ledger.Shares`, `Ledger.Close`, `Ledger.Blind` | Asked of plays in which each action helps one person: everybody gets a part of what is due up to a constant; the totals per `m j` differ by at most a constant; whom the way helps depends only on the number of choices so far. | The same for actions that help several persons at once: `ledger_share` has the shares, and totals cannot stay close if somebody gains whatever is done. |
| `Course.Sure`, `Course.Steps`, `Course.stakes`, `Course.byRecord` | A way without a lot picks one action at each choice of the play and may depend on all that has happened; what it gives a person is the mean over chance. Two numbers are read from what a person can still get: the most that one choice changes of it, and the most that all choices together can take from it, on average over chance. The record reads what each action leaves the person, against the mean of the lot. | The promise in every single course of the play instead of the mean over chance; what a choice takes as a part of what is left, in the place of the difference. |
| `Course.renewLaw` | Before each later choice the lot is drawn again with the same probability, independently, with the same weights. It may fall on the same person. | A new person for certain; weights that depend on who has been served. |
| `Others.Reading`, `.Chances` | A reading gives one number for each finite table of chances, for one goal at a time; the axioms speak only of tables with entries between 0 and 1. All others together are one side. | One number for a list of goals at once; a side for each other person. |
| `Others.sureHidden` | The greatest chance that some lot of the person makes sure of if nobody sees the lot of the other side. | `Others.sureShown`, `Others.sureSeeing`: one side sees the choice of the other one. |
| `Others.AxiomShown`, `.AxiomSeeing` | "Seen" means that one own option gives as much as all of them, "seeing" that one option of the others prevents as much as all of them. | An explicit order of the moves in the model. |
| `Others.Belief` | One law on each finite list of options of the others, whatever the options do. | A belief that depends on the table, such as the expectation that the others act in their own interest. |
| `Others.AxiomAtOnce` | For any two goals one common behaviour, which may use a common coin, gives both sides at least their numbers. | Independent lots of the two sides; with secret lots they are enough as well. |
| `Others.TrioRobot`, `.TrioReply` | The robot sees what the other people do before it acts. | A robot that does not see it: the least chance outside of the mean. |
| `Others.Contest` | In each move both sides choose at the same time; a plan may use everything that happened before. | Moves in turn; a side that forgets. |
| `Rough.Upto` | Right up to the factor `2^e`: neither of two numbers is more than `2^e` times the other. | An absolute error, as in `Rough.shift`. |
| `Rough.Near` | Two hierarchies with the same models, states, menus, waypoints, volumes and numbers. The errors are asked of the discounted chances of single steps, not of chances and durations apart. For the sharper bound the long-term level at the edge has to be right up to `ε₀` bits, too. | Errors in volumes, menus or waypoints. |
| `Rough.EvenMoves` | In each situation all moves that the robot can bring about take the same time. The time may differ between situations. | The same time in the whole hierarchy, which is a stronger condition. |
| `Rough.Steady` | At the last choice of a play, for one own action, the error of the power is bounded by a function of the misplaced chance alone. | The same over a whole play, where it holds for no `ζ` [by hand]. |
| `GoalFree.AxiomRough` | Every chance of every plan is right up to a factor; the power is wrong by at most `K` times the bits of error. | `GoalFree.AxiomLotRough`: only the chances of a seen lot; `GoalFree.shiftErrors`: misplaced chance. |
| `Wishes.meanRule`, `Wishes.drawRule` | The robot has a belief over finitely many types of its principal, and each type gives each action a value. The robot is soft on the mean of the values, or it draws a type by its belief and is soft for this type, with the same strength for all types. | A strength for each type; to help the most likely type; to help by a soft minimum over the types. |
| `Wishes.HintFree`, `Quest.drawStep_iff` | A hint just before a choice changes the probability of each action by 0 on average, in each choice taken alone. | The same demand for the whole play; only the value stays the same on average (`mean_iff_neutral`). |
| `Wishes.JoinsAlike` | Two types that find the same in all actions at hand count as one, with the sum of their probabilities. | Only types that find the same in all actions that there are. |
| `Quest`, `Quest.meanWay` | A play with events that the robot sees and whose probabilities may depend on the type. The belief changes by Bayes' rule with these events only: the robot's own actions tell it nothing. An action is worth what really follows. | A belief that is any function of the state (`Proposal`). |
| `Quest.drawStep`, `Quest.drawWay` | In every choice a new type is drawn by the present belief, and the robot does what it would do if this type was sure, now and later. | One draw before the play; a draw in every choice that counts what will really follow (`Course.lotEach`). |
| `groups`, `worstRule` | The worst off first reads of each action a group with values: a multiset of pairs, the number of humans whom a player stands for, and the player's value. The group may differ from action to action. | One list of players for all actions (`worstOfRule`). With it the axioms of `worst_iff` do not single the rule out: one sum with the factors `ω_i` meets them, too. |
| `SmallSay`, `CanTakeOver`, `Assured` | What one person can reach at one choice by saying other values, and what is assured to them there, whatever the others say. | The same over a whole play (`Course.SmallSayOnPlay`, `Course.ShareOfPlay`). |
| `HierOverseer`, `HierServed` | On a hierarchy of models each overseer has a list of orders, with a law of the move for each of them, and each person who is served has gains, a rate of discounting, a present goal and the waypoints that they aim at. These are data of their own: the theorems do not ask that the law of the model is among those of an overseer. | What an overseer can do read off the moves of the model, as in rounds. |
| `HierOverseer.Includes`, `.oneAtATime`, `HierProposal.unpreventedAny` | On a hierarchy of models a group of overseers is an overseer whose orders are what the group can do, each with a law of the move. "It can do what a member can do" means: for each order of the member it has one with the same laws in every state. One at a time: in each situation one member gives an order. If one is enough, the best overseer counts for each cell, so different cells may have different overseers. | The laws of a group read off the moves of the single persons, as in rounds; one overseer who is the best for all cells at once. |
| `OpenHier.worstCharge`, `.helpCharge`, `.asModel` | On a hierarchy of models, for a list of damages at the end, each with a strength: the sum of the strengths times how much the action raises the least mean of the damage that the robot can promise, or that can be reached if the humans help. The list says whether the harms are charged one by one, together, or in both ways. `.asModel`: the humans have one possibility only, the one of the model. | A damage on the way and not only at the end; a charge that reads how probable it is what the humans do. |
| `Served`, `Proposal.ServesAll`, `Proposal.ServesByLot` | Each person has a gain, a discount factor and a present goal of their own; the belief about the types and the restraints are common to all. | Restraints of its own for each person. |
| `OpenHier.leastEnd`, `.riseEnd`, `.conflictEnd` | A harm is a set of situations at the edge of the hierarchy. The least mean of a number there that the robot can still reach, if the humans behave as predicted; by how much an action raises it; and by how much the least total damage is above the least chances of the harms alone, added up with their strengths. | Harms on the way, before the edge is reached. |
| `HierProposal` | The proposed rule on a hierarchy: the present goal names the next waypoint to aim at; for each thing that the overseer can do there is a law of the move; the cells and the harmful situations lie at the edge. | `HierProposal.Ok` does not ask what `Proposal.Ok` asks in rounds: that the belief is a probability, and that the laws of the types, weighted with it, give the law of the model. No theorem needs it. |
| `HierProposal.KeepsAll` | An action keeps everything in a situation of a hierarchy: the present goal is met well enough, the value `Q_r` of the action for long-term power is at least the reference, what the overseer cannot prevent is expected to be at most its cap, nothing is contributed to harm, and no other action gives more than `U` units of assistance more. | The mean of the level `L` after the action in the place of `Q_r`: it is at least `Q_r`, so that condition asks for less. |
| `Proposal.May`, `.worstHarm`, `.harmWorst` | What the humans may do is a list of joint actions for each state, given as data beside the model. `W(s)` is the least chance of harm that the robot can guarantee: the least value over its actions of the greatest mean of `W` over the list. The third reading of the contribution to harm is the rise of `W`. | All joint actions on the menus: the special case of the full list. A list of laws in the place of a list of actions: the greatest mean over a law is one over the actions, so nothing changes, unless some mixtures are allowed and the actions in them are not. |
| `Proposal.harmHelped`, `.harmRisk`, `.harmNegligence` | With help: the rise of the least chance of harm that the robot and the humans can reach together. Risk: the greatest rise of the least chance of harm for a robot that knows the humans' way, over the ways that fix one answer for each state. Negligence: the risk less the least risk of an action at this state. In the tree in which the humans decide these are the variants 1, 3 and 4 of `Responsibility/`. | Ways to answer that depend on the past or on chance: the library fixes one answer for each information set, and an information set is a state here. |
| `Reactions`, `HierPeople`, `OpenHier.worst` | On a hierarchy of models a list says what the humans may do in each situation, with a law of the duration and landing for each entry. What they do may be random and depend on the whole past and on the robot's present action. The law of a hand-over stays the one of the hierarchy. | Humans who also choose the result of a hand-over: a hand-over says which finer state a coarse state stands for, and that is not something that they do. |
| `OpenHier.rounds`, `.playTree` | For the degrees of responsibility a play on a hierarchy of models becomes one in rounds: one round for a move, one for a hand-over. In front of a hand-over stand two decisions with one action each. Durations are left out. Two nodes belong to one information set if the situation is the same. | A tree in which the players also remember the durations: no reading of the contribution to harm depends on them. |
| `Constrained.SharesOrder`, `.SamePenalty`, `.SameOthers` | The order of the actions by probability is unchanged if the margin and the margins that the actions leave are multiplied by the same number; below a margin `k` a shift of all of them changes no probability among actions that differ in long-term power only; from `k` on it changes none among actions that keep the margin. | None is required; they tell versions apart. |
| `Constrained.StepRule.applied`, `chainRule` | A habit gives a number for each state and action; one application of the rule gives, for all states at once, the soft choice for the scores that belong to the habit. | Only one state is changed at a time. |
| `Proposal.stopOnly`, `HierProposal.stopOnly` | The given sets of end states are replaced by one, "the robot was not stopped"; which ends count as stopped is given. | All sets that the overseer may want to prevent (`Proposal.cells`). |
| `Constrained.IsHint`, `.HintNeutral` | A hint is a law on finitely many signals, with a belief after each whose mean is the belief before; it comes before the choice and costs nothing. A way to read a belief is neutral if its value stays the same on average under every hint. | Hints that take time, or that depend on an action. |
| `Proposal.typeValue`, `.assistGuess` | What an action is worth for one type of the principal; the version that assists one type, named by a function of the state, as if it were sure. | The mean over the belief (`Proposal.assist`). |
| `Proposal.shown`, `.seen` | Each choice is split into two rounds: the robot acts, then the humans answer. Beliefs, forecasts, gains, ends and discounts are those of the first model. | Humans who see the action only sometimes. Variant 4 of the degree of responsibility is not treated here. |
| `CopyFree`, `CopyFreeAll`, `ContData` | A further action with the data of an action on the menu takes nothing from the actions with other data; or nothing from any action but that one, further copies included, as (K14) asks. The probability of an action is continuous in the data of all actions. | Both on data of any kind; (K14) is the second one for the data of a rule with one limit. |
| `RatioOfDifferent`, `shareRule` | On menus without copies, the ratio of two probabilities does not depend on the other actions; all copies of an action share one weight, which depends on the data alone. | One weight for each action, copies included: Luce's rule. |
| `Constrained.EqualAlike`, `.BetterSomewhere`, `.BetterUpTo`, `.BetterEverywhere` | Equal data have equal probabilities; three strict forms of (K8): better in something and worse in nothing; the same, where a better level has to count only if the other action is below its target; better in everything at once. | (K8): at least as probable. |
| `Constrained.lossMean`, `.lossChance` | The mean loss of one play, and the chance that its loss exceeds a number. A loss is what the rule itself reads: for each choice the level now less the expected level after the action. | What happens (level now less level afterwards) may differ much more; `Held.power_tail` bounds that too, if no landing differs much from the mean. |
| `Constrained.bestGoal` | The greatest chance with which the principal can reach a goal, if the others act as forecast and the robot follows its own policy. | The chance under a forecast of what the principal will do. The two need not order goals or states alike. |
| `OpenHier.withAim`, `SeenFirst.seen`, `.unseen` | A person plans before the robot moves, or answers to what it has just done. Both are models in rounds of the same hierarchy. | Persons who see the move only sometimes. |
| `OpenHier.hiddenLeast`, `.lotRise` | On a hierarchy: the least chance of harm that the robot can promise if it draws lots and people act before they see the draw; and by how much the present lots of a policy raise that chance at worst. | `OpenHier.worst`: people see what the robot does before they act. |
| `PlanBook`, `OpenHier.withPlans` | The robot chooses plans. A plan names an action in every state and says when it ends; while it runs it binds the robot, and people know what is left of it. If its action is not available, the robot is free again. | A choice at every step; or people who do not know the plan. |
| `OpenHier.Settles`, `.TimeShrinks`, `.ShrinksBy`, `.GrowsSlowly`, `.Ceiling` | Conditions under which some policy fits the note's rule although plays may go on for ever and infinitely many situations are possible: the values of the cut plays converge uniformly in the policy (`Settles`); the mean discount factor of each move is at most some `q < 1`, and the values of `V_L` at the edge are bounded (`TimeShrinks`), and moreover one of three: each move shrinks later numbers of goals by such a factor, and those at the edge are bounded (`ShrinksBy`); `k` moves away they are at most `C_k` for every policy, with `∑ 1/C_k = ∞` (`GrowsSlowly`); or `ζ < 1`, and they have a ceiling that no step of the recursion raises (`Ceiling`). | Finitely many situations (`steady_exists`). For `ζ ≥ 1` a ceiling is not enough (`Garden.ceiling_not_enough`). |
| `OneHumanWorld` with `.Ok`, `.reach`, `.model`, `.data`, `.chance`, `.adds`, `.count`, `.luck` | A world with one human and a robot: places, what each of them can do there, and the law of the next place for each pair of actions; each move takes one unit of time. Its data for the note's rule: the waypoints are all pairs of an action and a place to which it can lead, all of the same volume, and the chance of a waypoint is the chance to get to its place with its action. If people want nothing in particular they do one fixed action. | Several humans, times that differ from move to move, laws of what people do if they want nothing in particular: all these are possible in `OpenHier`, but not read off from a world there. |
| `OpenHier.Garden.garden` with `.world`, `.Spot`, `.Deed`, `.waysOn`, `.onward`, `.toNext`, `.extra`, `.worth`, `.low`, `.ceil`, `.stage`; `.Sizes`, `.Thresholds`, `.near`, `.closedLow`, `.lockChance`, `.lockWeight` | An example in which no policy fits: an endless road, at each gate of which the robot may open a garden, and places beside the road that make its choice almost a threshold. The number of goals and the value of `V_L` are given where play ends, as in the published note; here they differ from place to place, and the values of `V_L` are bounded. | Plays that end have exactly one policy that fits (`consistent_exactly_one`). |

## 2. How the AI players behave in a model

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `PolicyModel` | The probabilities of an AI player's actions at a move may depend on the metric's values of these actions there. | Fixed behaviour is the special case that reads nothing. |
| `roundStay` | In the Round domain a change of behaviour is drawn once per round, when the round lands. | In continuous time: a rate per unit of time, drawn together with the wait. The players do not see the change. |
| `adversary` | The worst case is taken for each human and each goal: all weight on the actions with the least capability. | The ambiguity of the world is not part of it; see the last section. |
| `withCommitment` | A commitment is visible to everyone: the information states show it, and the menus keep only what it allows. | Hidden commitments are not defined. |

## 3. Hidden moves within one event

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `IsHiddenPairAt`, `IsSwapAt`, `IsSwapOn` | Two neighbouring moves within an event may change places if the first is hidden: the second player sees nothing of it, or the two play one joint law; and both orders lead to the same states with the same probabilities. | A relation between models, not a function (ruling 107). |
| `IsReordering` | A finite chain of such swaps leads from one model to the other, each with the policies played in it. | Infinite chains are left out. |
| `IsModelReordering` | The same for the models alone: a finite chain in which any profile on the menus, played in two consecutive models, gives such a step. | One and the same profile is played in both orders. |
| `GroupEvents` | A model whose events are simultaneous moves of a group: each member moves once and sees only the state before the event, and what it does is recorded until all have moved. | The order in which the moves are written down is an argument. That the rounds of the library have this form is not proved. |
| `waypointChain` | The probabilities of the n-th waypoint from a start state, with the weights of the moves. | Plays that end before the n-th waypoint are missing from the total. |

## 4. Options and coarser models

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `MacroSpec`, `macroForm` | A coarser model in which one player chooses options, each of which lasts until play enters a cell that ends it. | One deciding player at a time. |
| `EventGameForm.leaveEarly` | The player follows an option and may change, after every move, to the option that a given function names. | An option that runs until play enters a cell that ends it (`MacroSpec`). |
| `InputsAgree` | What the metric reads at a coarse state is what it reads at the fine states that it stands for. | A named hypothesis: the coarse model is exact under it, not in general. |
| `CellsKept` | From the weights of a cell every option ends in the weights of the cells that it reaches. The data may differ within a cell. | A named hypothesis: the coarse model is exact on average over the weights of a cell. |
| `optionForm`, `optionMemory` | The choice of an option is a move of its own; or the running option is part of the state. | Both. |
| `RecordModel.recordWeights` | The coarse state is the list of the options so far and the coarse states they led to. A fine state weighs as much as its chance given this record. | Weights that are fixed for each cell; then the coarse value is exact only under an assumption (`CellsKept`, `InputsAgree`). |
| `StopRule.chance`, `.stopKernel`, `.stopConst` | After every step an option ends with a chance that its own rule gives, and surely where the play ends. | An option that ends in given cells (`MacroSpec`); or that is given up for another one (`leaveEarly`). |

## 5. Waits

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `dtCount`, `perStateCount` | A state with a wait of length d counts `(1 − a^(ζd))/(1 − a^ζ)`; or every state counts 1, however long its wait. | Both. The first does not change when a wait is cut in two, the second does. |
| `eventRule`, `capRule`, `capMeanRule` | A random wait enters the count by the mean over the wait; by the power `ζ` of the discounted probability; or by a mixture of the two. | All three; an axiom selects each of the first two. |
| `SplitOf` | New states may be put inside a wait, if this changes neither the old states nor the law of the old states with their times. | A relation (ruling 107). |
| `GoalSplitOf` | The same, with the humans, their weights, their goals and the volumes carried along. | At the new states the goals are free. |
| `GoalSplitOfStrict`, `HeldSplitOf`, `QuietSplitOf` | At a new state no goal holds; or exactly those goals hold that hold during the wait; or, in addition, the new state brings no news about what comes. | All three. They differ in what power is during a wait. |

## 6. What people observe

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `InfoAdm`, `ObsAdm` | With partial observation, goals are states of the world, or what a person can observe. | Both; an axiom selects each. |
| `seqCount`, `cellCount`, `beliefCount` | What is counted: sequences of observed goals; paths of world states with aims at observations; sequences of observations, starting from a belief about the hidden state. | All three. |
| `EventCountObject` | Which events count as steps of a person's path goals is an argument of the count, for each person (ruling 116). | It is not part of the world model. |
| `KindCountObject`, `SubRounds` | The kind of an event (who decides, which part of a round) is a label that the count may read; one round may be played in two parts. | A count that ignores the label is a special case. |

## 7. Goals and their weights

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `ActModel`, `actCount` | A goal may be "this action, then this state". `θ` says what happens when an action is split into two copies: with `θ = 1` the copies share the chance of success in proportion to their volumes, with `θ = 0` each copy can be aimed at by itself. | Both readings; for `ζ ≠ 0` they exclude each other. |
| `OneTargetAt` | A person aims at one waypoint at a time, so the chance of a path is the product of the chances of its steps. | Assumption T of the note on trajectories, read below the state from which one counts. |

## 8. Renaming

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `GameSig.Relabelling`, `RelabelledAlong` | Two models are the same up to names if bijections of players, event types, information states and actions carry one to the other. Menus are compared as ordered lists. | Maps that merge names are left out. |
| `AxiomRelabelC` to `AxiomRelabelL`, `AxiomRelabelCount` | The value of a metric does not change under renaming; one candidate axiom for each level. | None is required. |

## 9. Processes that run side by side

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| (I7-Zr), (I7-Sr) | The axioms on adding a second process are asked only of people who count in both processes. | Asked of everyone, no object meets the hypotheses of the theorem built on them (`FirstTheoremIPZ` holds emptily). |
| `ParFaithful` | What the joint model does not read from a part is fixed by what it reads. | A named hypothesis. |
| (I7-Zm), (P8-Zm), `ParMatchAt` | The axioms on adding a process that is decided at once are asked only of pairs of processes in which the capabilities multiply: movers and counted humans are matched, and every play of both ends with a waypoint move. | (I7-Z), (P8-Z) ask it of all pairs; then no power meets them together with (I5a). |
| `mapGAC`, `TickWaitFactors` | A capability changed by a function: the value `ψ(C)` everywhere, with the discount rule of `C`. The factors by which sure waits multiply a capability, given as a function of their duration. | (CD-t) says that such factors exist; the theorem on a changed capability has to name them, because the changed capability keeps them. |
| `ExactWaits` | Every wait takes a sure time. | A named hypothesis; random waits are left out there. |

## 10. The setting of the EMPO paper

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `Acyclic`, `PaperLaws` | The paper's game form in which no state can recur, with the paper's laws. | Forms with recurring states are left out. |
| `paperC` | The capability is the mean of `γ^τ`, `τ` the first time at which the goal holds. A goal that holds at the start counts 1. | |
| `AxiomCF`, `AxiomCFs` | A risk that everything fails at the next step, whatever happens else, multiplies the capability by the chance that it does not; in the second version by some factor that depends only on this chance. | `AxiomCM` (chances multiply if nothing else can happen). For risks at the start of a wait: `AxiomCFtSM`, `AxiomCFtTick`. |
| `AxiomCDs`, `AxiomCD`, `AxiomCR` | A sure step costs a fixed factor. The second round before a sure success costs the same factor as the first. A risk may come before or after a sure step. | With waits: `AxiomCDtSM`, `AxiomCDtTick`, `AxiomCRtSM`, `AxiomCRtTick`. |
| `AxiomCN` | No capability lies below 0, which is the value of a goal that cannot be reached. | Left out where consistent delay is asked for, since it follows there. |
| `LossNotMadeUp` | One person's loss from the level `x` to `x₀` is not made up by any gains of a given number of others. | The number and the levels are arguments; the bound is a theorem. |
| `MenuOptimal` | A menu size is optimal among a given set of sizes if none of them gives a larger sum over the goals. | |
| `AxiomP5aSMEq` | The axiom (P5a), on a common factor on all capabilities, asked only between situations with equally many counted people. | The paper's wording, without this condition, stands beside it. |

## 11. Responsibility

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `pathLawH`, `HistRes` | Policies and the resolution of ambiguity may read the whole history. | Resolution per state is a special case. |
| `treeView` | The tree of a model from a start state, in the tree type of the published library: the decisions of the opened players stay open, the others are chance with the probabilities of their policies, and ambiguity is resolved per history. | Moves with a single successor get no node. |
| `embed` | The other direction: a tree of the library as a model, with one move for each node that is not an outcome, and no waits. The owner of a node sees its label, the ambiguity agent sees the node. | Which moves are waypoints is an argument; the default is every move (ruling 53). |
| `viewRb`, `viewRf` | Backward and forward responsibility on a model are those of the published library, read on the tree of the model's histories. | No new formula. |
| `blamedPlays` | The plays for which a group bears a backward responsibility other than 0 under a given measure. | |
| `NoUncertainty` | The only thing left open is what the opened players choose: the people assessed, and others whose choices are left open. | |
| `DominantAlong` | At each of its decisions in the play, whatever the others do and however ambiguity is resolved, the group could have taken the action of the plan, with suitable later choices, without making the undesired outcome more probable. | Asked along one play, not everywhere. |
| `PerfectGroupRecall` | If the members of a group have the same label at two moves, the group has the same record before both: the labels and actions of its earlier moves. | `PerfectGroupRecallAll` asks this at all histories and is stronger. For one member it is the perfect recall of this player. |
| `CompleteInformationAtDraws` | At each of their moves the people assessed know the history and the chance draw of the move. | `CompleteInformation` asks for the history only; that is not the library's complete information (`not_CompleteInformationCounts`). |
| `Resp.lotSum`, `.doubtSum` | Along a history: what the lots, and what the points of ambiguity, add to the probability of the outcome. With the shares of all players they add up to 1 or 0 (did it happen) less the probability at the start. | The whole rest is given to nobody, without a name. |
| `Resp.SeenLots` | Every lot shows in what is decided after it. Then lots add nothing on average. | With a hidden lot the average can be below 0 (`not_LotsFair`). |

## 12. Beliefs, assistance games, and models held as codes

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `Filter`, `IsBeliefAt` | A memory with a rule for updating it, and a map from memories to beliefs; the belief at a memory is the posterior given that memory, where every visit to a state with that memory counts. | At memories of probability 0 the belief is free. If a memory can recur along a history (not `MemTicks`), this is a ratio of expected numbers of visits and no conditional probability. |
| `Mind.Sensor`, `Mind.SeesOwnPlay` | What a player perceives of a move: a function of the event type, the states before and after the move and the action. The second: from a reading the player can tell whether the move was its own, and then its information and its action. | The length of a wait is not perceived, unless the state records it. |
| `Mind.occ`, `Mind.IsPosteriorOf` | The expected number of visits to each state; a belief is a posterior of a measure if the belief times the total mass gives the measure. | Division by the mass, which is not possible at 0 (plan L9, open). |
| `Filter.IsBayes`, `UpdateRule` | A filter is exact if every single update is, for every memory and every reading. An updating rule is any function from the model, the assumed behaviour, the sensor, the belief and the reading to the next belief. | Bayes' rule is one updating rule; candidate axioms stand in `notes/updating-axioms.md`. |
| `UtilMeaning`, `Assist` | What a utility means in a model: a reward for each move, received at its landing, a factor that can end the sum, a final value, and the person's own discount of waits. An assistance game names the person whose utility is unknown and the AI player's prior. | A reward alone; a function of whole histories; the analyst's law of the utility, which can differ from the prior. |
| `cirlStep`, `tiltStep` | Two updates of the belief about the utility: by the probability of the action seen; or also by the discount and the stopping factor of each utility. | Both, side by side; they agree if all utilities discount and stop alike. |
| `beliefForm`, `beliefPolicy` | The assistance game with the belief in place of the utility: the others act as the belief predicts, by the mean over the utilities. | |
| `PlaysLabel` | The others follow the behaviour that belongs to the label (their hidden goal); the robot's own moves do not read the label. | |
| `ReadsMenu` | A rule reads the values of the actions on its menu only. | |
| `CodeSpec` | A state holds a label, the code; a map gives each code its model. All models of one map share the signature and the type of states. | `CodeSpec.Bundled`, a signature and a type of states for each code; no theorem yet. |
| `RefersAfter`, `WellNested` | A model refers to a second one if some state that it reaches after at least one move holds the code of the second. Well nested: there is no endless chain of such references. | References counted from the start state on, where every state holds a code: then there is an endless chain as soon as there is a code (`isEmpty_of_refersBelow`). |
| `InnerMetric`, `innerStep` | A quantity of a model that reads the same quantity of the models held where its moves land, each read from its own start state. For models that refer to each other in a circle this is a fixed-point equation, which may have no solution or many; such constructions are marked. | A held model read from the state that holds it (`CodeSpec.atState`); the values can differ (`self_readings_differ`). |
| `Mind.powerUnderCredence` | "The power under uncertainty" is the mean, under the AI player's credence, of a metric that is computed for each hypothesis. | The same metric on a model in which the hypothesis is hidden from the humans too (`Mind.HiddenStart.form`). |
| `Mind.agree_iff_propOn`, `Mind.agree_iff_scaledOn` | "The same belief after every record of positive probability": positive under both priors, or positive under at least one. | The mix of the two readings, which gives a false statement. |
| `Mind.shownBy` | Sharing as a record that is shown: the receiver sees the record that the sender holds when it shares, so not what the sender learns by the sharing move itself. | `Mind.toldBy`, a message. |
| `Mind.toldBy`, `Mind.TalksBy` | A message is an action of the sender from its menu. The receiver reads it under its own model of the sender, in which the law of the message depends on the sender's record only. | Neither variant assumes that messages are free of cost or true. |
| `Mind.MessageOnly` | Which message is sent changes neither the law of the next state nor what the receiver perceives beside the message. | Messages with side effects; there `told_eq_shown` is not claimed. |
| `CIRL.onWeight`, `.Alike`, `.Right`, `.LandingTells` | The discount of the wait times the stopping factor, for one label and one move; alike for all labels that are possible after the move. A value read from the plain posterior is right if it is the mean of the per-label values; this is asked for all rewards and all values of the ends. The state after a move tells which move it was. | A value that is right for the given rewards only. |
| `Mind.ErrSensor`, `.errWorld` | The reading of a move is drawn from a law that depends on this move alone. In the larger world the state holds the last reading, too; behaviours do not look at it. | Errors that depend on earlier errors: they have to stand in the state of the world. |
| `Mind.ReadingLaws`, `.Possible`, `.Merge` | The readings are drawn independently, each from the law of the true hypothesis. A belief holds a law possible if it gives weight to a hypothesis with this law. Two beliefs merge along a sequence of readings if their difference tends to 0 for each hypothesis. | Beliefs that are equal from some reading on (`Mind.Coins.never_agree`). |
| `CIRL.presentGain`, `.presentFactor` | What the principal wants may change with a move. A move counts by the wish that holds before it, an end by the wish that holds then. | By the first wish, or by the last one. |
| `CIRL.teamValue`, `.NoLabelTwice` | Principal and robot choose both rules before the play, with one reward; the value is the mean over what the principal wants. No player meets the same information twice in a play. | The principal follows a fixed rule and the robot answers it. If someone meets the same information twice, a lot can help (`not_LotsNeverBetter`). |
| `CIRL.stepLik` | The principal acts, with a rate that depends on what it wants; the robot sees after every short step whether it has acted. | A belief that reads only the act, not the time before it. |
| `Mind.keepOld` | After an observation that had probability 0 the old belief is kept. | Back to a fixed belief (`resetAt`); a plausibility order with several levels. |
| `Mind.bayesAll`, `.bayesLikeliest` | A set of laws is updated law by law; or only the laws are kept under which the record was most likely. | One law. With either rule a plan that is best in the beginning by its least mean need not stay so. |
| `Mind.slowValue` | A look into the memory is part of a move and takes time, by a factor that depends on what is stored. | `agent_never_worse_full`: looking is free. |
| `Mind.Union.step`, `.Reads` | Codes may stand for models of different make; a move that lands in a state with a code reads the value of that code. | Models of one make with different data (`CodeSpec`). |

## 13. Aspirations

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `PropagatesFrom` | From some point on, every aspiration is a non-empty set that the rule splits among what can come next. | The weak reading. |
| `PropagatesAt` | The aspiration is passed on step by step, as in the paper's first algorithm. | The strong reading. |

## 14. The power metric on a hierarchy of models

The readings are in `notes/hierarchy-metric.md`, Sections 1 and 6. In short:

| Point | Used | Beside it |
|---|---|---|
| A waypoint | the action, the landing and the state after the hand-over (`Hierarchy.count`) | the action and the state after the hand-over (`mergedCount`) |
| The value of the robot's action | reads only what comes after the choice (`metricQ`) | counts the move itself (`metricQMove`); ruling 118 |
| (H1), no gain from consistent detail | asked for stretches of one fine move (`AxiomH1Step`) | as worded, which the count does not meet (`not_axiomH1_real`) |
| "Consistent" detail | the capabilities of the parts add up to at least that of the whole | equality |
| (GR), generic refinement | an axiom about the yardstick `p₀` of each model | a rule for choosing the yardstick |
| Discounting | the models hold durations, the discount is a parameter of the metric | probabilities that are discounted in the model |
| The list of waypoints | a given list, so that a waypoint of probability 0 is a goal when `ζ = 0` | the support of a law |

The axioms that hold exactly for this metric (`notes/weighted-metric.md`; none is required):

| Point | Used | Beside it |
|---|---|---|
| What a power metric is (`HierMetric`) | four functions `V`, `I`, `P`, `L` of the hierarchy and of the given values at its edge, for every finite type of players | |
| The models on which the axioms are read (`MetricClass`) | sound laws with finite support, no recurrence, positive weights, no negative wait, counts of at least 1 at the edge; the model that the robot expects has laws of total mass 1 | |
| What the count at a situation reads (`AxiomV1`) | the list of its waypoints with volume, law of the wait and later count, the volume as one product | the weight of the action and that of the state apart (`AxiomV1Apart`) |
| A state modelled as two (`AxiomV6State`) | the two parts share the chance in proportion to their volumes | an action modelled as two (`AxiomV6Act`), whose copies share the chance or not |
| The unit of the power of one player (`AxiomBits`) | halving a chance costs one bit | |
| The unit of long-term power | a constant power is its own long-term power (`AxiomSteady`), or up to one constant (`AxiomSteadyUnit`) | |
| A move whose duration has any law (`WholeLow.AxiomLawOnly`) | only the joint law of the time and of the later long-term power counts, not how the model lists its branches | without it, the durations may also be read by something other than their probabilities |
| "A longer wait does not count more", for random waits (`TimeCountAxioms.sooner`) | the arrival is at least as likely by every time | longer in the mean; or for sure waits only, as in the list for laws with finitely many values |
| The axioms for durations with any law (`TimeMetricAxioms`) | for each of the four levels there is one function of the data that the level reads, the same on all hierarchies, and the axioms speak of these functions | axioms on the values on hierarchies, as in `MetricAxiomsUnit`. Every list of data with positive volumes occurs on some hierarchy, so the local form asks for no more [by hand]. |
| Plays that may never end (`EndlessAxioms`, `Hierarchy.cut`) | the values are the limits of those for plays that are cut after `n` moves and hand-overs, as `n` grows; at the cut the count is 1, and long-term power is any number, with the same limit for each; long-term power is asked only where time runs on and its values at the edge are bounded below | the least solution of the recursion as the definition (it is a theorem now: `endCount_le`); a cut after a given time instead of a number of steps |
| Time runs on (`Hierarchy.RunsOn`) | for every positive rate the mean discount over the next `n` steps goes to 0 at every situation; a condition on the model, in which no number of the metric occurs | only for the rate of the metric: then the class of models would depend on the metric |
| The duration of a sequence of pieces (`RandTime.ofWait`) | the sum of independent times with the laws of the pieces | pieces that depend on each other |
| "This axiom does not follow from the others" (`WholeMetric.OnlyBreaks`) | some power metric with (P0) and (L0) meets the other 30 axioms and not the list | (P0) and (L0) themselves are not tested in this way |
| Which human lives which life (`Lives.AxiomLives`, `Lives.AxiomHumans`) | Only the number of humans who live each life counts; the numbers `ω_h` of the players go with the lives. | the same in each situation, taken alone (`Lives.AxiomMoments`), which asks for more; two players may exchange their lives whatever their numbers (`Lives.AxiomSwapPlayers`), which contradicts "split" (`Lives.not_swapPlayers`) |
| `WholeLow.TopAxioms`, `MetricAxiomsTop` | The axioms where long-term power may be `∞`, at an edge after which nothing comes. Raising a later value to `∞` raises the long-term power; `∞ + c = ∞`. | Steady state, "more present power is more" and "no compensation" are asked for real later values only; for `∞` the second follows (`topRule_monoPower_top`). |
| `WholeLow.IsWeakEquiv`, `.LowAxiomsWeak`, `.IsPull` | The axioms on chance and on one move where more is only never worse; an effect of time on the later value, seen from the present power, that adds up over time and keeps the order of the values and of their losses. | More is strictly more: (M2), (L4). |
| `WholeLow.LowAxiomsFree`, `.lowRuleAny` | The axioms on one move without "no compensation"; the formula for any real `η`, where 0 stands for discounted sums. | With (L6): `η > 0`. |
| `FlatAcross`, `OwnCounts` | "A goal is a path" across a step from one situation to the next, each with a count of its own. | One count for all situations. |
| `Births.IsMean`, `.meanOf` | Axioms on a value for groups of people that is a mean: one player has their own power, a common gain counts in full, players can be split, and a further player changes no comparison of two groups with the same number of humans; the means `−(1/λ) log₂ (∑ ω 2^(−λ x)/∑ ω)`, for `λ = 0` the plain one. | Comparisons of groups with different numbers. |
| `Births.AxiomSepEqual`, `.HasDivisor` | (P2) only for two groups with the same number of humans; the metric `−(1/ξ) log₂ (∑ ω 2^(−ξ x)/u(N))` with a function `u > 0` of the number `N` of humans. | (P2) for all groups: then `u` is constant. |
| `Births.AxiomEquals`, `.AxiomShares`, `.AxiomJoin`, `.AxiomPresent`, `.AxiomPresentUp`, `.AxiomPresentDown`, `.AxiomMoreEquals`, `.AxiomBirthsNoGain` | What a metric may say on births, one axiom for each line of the table in `weighted-metric.md`, Section 6.1. | |
| `Births.RankEqual`, `.IsCritical`, `.AxiomNoCompRank` | The axioms read as statements on a ranking of groups; a power `c` such that one more human with it never changes the rank; no compensation, read on the ranking. | |
| `Births.Life`, `Births.CountRule` | A life has a power in every situation, also before the birth and after the death, and is alive in some of them. Who is counted in the sum over humans is a separate rule: all; those who live where the sum is taken; those who live at the evaluation. | "Alive" as "named by the argument of the evaluation" (`notes/model-design.md`, Section 6.6). |
| `Births.longLow` | In the tables on births and deaths the last situation of a model lasts for ever, so the value at the edge depends on who is counted. | A value that is given at the edge. |
| `Births.AxiomNoRepugnant`, `Births.AxiomNoSadistic` | Both name a level `b`, just above which a power is called small, or which separates two kinds of additions. | |
| `Births.IsKindGroup`, `.KindGroupAxioms`, `.HasKindWeights` | Groups in which each player also has a kind; (P1) to (P5) for them, where a raise, a split and a further player keep the kinds; the metric `−(1/ξ) log₂ ∑ ω c(k) 2^(−ξ x)`, with `c = 1` for one kind. | One kind only: the published metric. |
| `Births.SeenPower`, `.SeenAxioms` | Of each human the metric sees the power at the situation `u`, whether the human lives now, at the evaluation `s`, and whether it lives at `u`. If everybody lives at both, it is the published metric. | A metric that sees the whole life (`Births.WholePower`). |
| `Births.AxiomSeenAbsent` to `.AxiomSeenOrder` | The eight axioms over time in the table of `weighted-metric.md`, Section 6.1. Each speaks of long-term power `L` at the evaluation, for all courses of events and all lives. | Read on one rule of counting (`Births.CountRule`), as in the verdict tables. |
| `Births.CommonGain`, `.CountsOnly` | If the power of everybody rises by `c ≥ 0`, whether they live now and there or not, so does the power of the group. Only certain players count: the power of a group is the one that these players would have as a group in which everybody lives all the time. | A gain only of those who are counted (the same for the three rules, since the others do not enter). |
| `Births.AxiomSeenOrder`, read by `.order_moment` | An earlier and a later evaluation compare two situations that can come next in the same way. | Own values (`Births.AxiomSeenOwn`), which asks for more (`Births.perNow_spec`). |
| `Births.WholeAxioms`, `.AxiomWholeReach` | A life is a power in each situation and the set of all situations in which the human lives, past ones included, and those that cannot come about any more. *Reach*: only what can still come about from the evaluation on matters. | How long a human has lived: no time is recorded in this set. |
| `Births.WholeOf`, `.CountsWho` | A metric that may look at whole lives, is a given metric of one moment `Φ₁` where everybody always lives, whatever the evaluation and the place, and in which a common gain counts in full; only certain players count: the power is `Φ₁` of them. | A value that depends on the evaluation or the place even where everybody always lives. |
| `Births.Who`, `.wholePower` | A yes or no for each whole life, each evaluation and each situation where the sum is taken: who is counted. | Any weight of at least 0 (`Births.HasWholeWeights`). |
| `TimeCountRest`, `nowCount` | The axioms on the count for waits with any law, without "some wait leaves something"; the count in which only the probability to arrive at once counts. | `TimeCountAxioms`. |
| `WholeLow.EndRule`, `.AxiomEndCut`, `.EndAxioms` | A rule for one move that may also read the power where the move ends. A move may be cut in two where power is still that of the beginning. The other axioms are asked of the moves at whose end the power is that of the beginning. | A cut where power has changed: then one has to say what it is there (`WholeLow.lineEnd`: on the line between the two). |
| `KindTimeCountObject`, `AxiomRecKindTime` | A count that may read the kind of an event and how long it takes; one function of kind, duration and successors for all models. | A count that reads only the kind (`KindCountObject`), or only the duration (`SMCountObject`). |
| `kindTimeCount`, `kindEventCount` | A wait of kind `k` counts and is discounted at the rate of its kind; or every event has a factor for its kind and one for its duration. | Both. With a factor for each event, a wait that is cut in two counts differently. |
| `LikeWay`, `likeCount`, `bestCount` | Goals share features; in each feature only the best goal counts. If all goals have the same shares, only the best goal counts. | Goals all count in full (`timeCount`); or each is weighted by its part in what all goals like it add (`ratioCount`), which can fall when a goal is added. |
| `Likeness.OneByOneAxiom`, `.LikelierAxiom`, `.ExchangeAxiom`, `.SplitAxiom`, `.PathAxiom` | An axiom on the count for one goal beside given other goals: the shares of all of them are given, and the axiom is asked for all data. A path has shares of its own, and so has each half of a state. | Asked for all shares at once these axioms fail (`bestCount_iff`). The shares of a path may be fixed as the products of those of its steps (`Likeness.inSteps`, `.path_steps`). |
| `Hierarchy.timeCut`, `.timeLong`, `.bothLong` | A play that may never end is cut after a length of time, or after a time or a number of steps, whichever comes first; a given value is written at the cut. | A cut after a number of steps (`endCount`). If time runs on, all have the same limit. |
| `WholeLow.PeopleMay`, `.Conduct`, `.worstLow`, `.bestLow` | People may do anything that is possible to them, as a function of all that has happened; the two numbers are the least and the greatest long-term power over all such conduct. | `metricVL` with the usual conduct of people; it lies between the two if the usual conduct is possible. |
| `WholeLow.IsShrink`, `.IsScale` | An effect of time on distances: every wait makes every positive distance smaller, and short waits have small effects. A scale is a convex falling function on which every wait is a shift by its length. | Discounting by a constant rate is the scale `−log`. Effects that jump, or waits without effect, are not covered. |
| `Duel.ownMenu`, `Duel.bothChance` | What one person can do, given how the other is expected to act; and the chance that both reach their goals. The power of each does not show whether their goals exclude each other. | `Duel.Ladder` and `NetWaits`, which read it from sets of goals. |

## 15. Steerability

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `AxiomSP1a` to `AxiomSP8`, `sixAxioms` | The axioms of the steerability note on the aggregate of a fleet, read on lists of any real numbers or of numbers at most 0. | None is required; on lists of any real numbers each of the six is independent of the others. |
| `FleetZeroForm`, `FleetAddForm`, `fleetW`, `KindForm` | The forms that the axioms leave: F⁰, the plain sum, weights for the robots, a weight for each kind of robot. | Side by side with F. |
| `AxiomSP8off`, `KindAddOff` | Additivity for one robot up to a constant. | As stated in the note, additivity leaves no weights. |
| `StratSetting.WFSupp`, `CellsIndep` | The laws of a setting are asked at outcomes that can occur, and independence only for the cells. | Stronger hypotheses, as in the note, imply these. |
| `Uncompensable` | All robots have the value `x`; the loss of `δ` by one lowers the aggregate, whatever new values from a given set the `k` others get. | |
| `AttCaps`, `AttAxioms`, `PrevAxioms` | The axioms behind the two forms of one robot's steerability. Left out, since no real value is possible there: for the attainment form lists in which every capability is 0, for the prevention form lists in which some capability is 0. | |
| `overseerModel` | The overseer's choice of a strategy as a model of one round: the next state is the outcome, and the goals are the cells of one robot and the set of all states. | Without the last goal it lies outside the domain. |
| `EventBehaviour`, `EventGoalMet` | A prevention goal is read event by event (ruling 52): the robot's behaviour in an event is the ordered list of its moves there. The event in progress is not counted. | Counting the event in progress; goals by single moves. The recursions and Proposition 3 hold for both starts. |
| `eventCapOpt` | The best chance of a prevention goal for an overseer who knows the state, the cells still to be avoided and the robot's earlier moves in the same event. | `ObservesEvents` says when the overseer's information is enough for this. |
| `IsEventGreedy` | The greedy overseer has one plan for each cell and keeps it until the tested event ends. | The recursion of the note read word for word counts moves twice (`not_literalBound`). |
| `Steerability.steerHardest` | The hardest goal of prevention counts once more, with weight `w`; `w = 0` and `w = 1` are two known forms. | `steer ζ`, where the exponent sets how much hard goals weigh. |
| `Steerability.DelayAxioms` | If all goals are delayed alike, steerability falls by an amount that depends only on the delay and on the number of goals. | `PrevAxioms`: the delay only keeps the order. Then the forms with a finite `ζ` are possible, too. |
| `Steerability.fleetCost`, `.AxiomSP4c` | Every robot beyond the first costs an amount that depends on the number of robots, even if it is very easy to steer. | `fleet`: a robot that is very easy to steer costs nothing in the limit. |
| `Steerability.ScaleLaw`, `.RequirementScales` | How much steerability is asked of a robot depends on its power, and a multiple of the power gives a fixed multiple of the requirement. | A requirement that is proportional to the power in bits. |
| `Steerability.NotedGoalMet` | A goal of prevention may name what came of an act (a push that failed, a gear that broke), by notes taken after each move. | `EventGoalMet`, which names what the robot did. |

## 16. Groups and ambiguity

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `Groups.ReadsOwn` | A group's strategy is a tuple of policies; each member reads its own information state only (decision 9). | Pooled strategies, which read what all members know, stay the form of what a modeller believes of others (ruling 4). |
| `Groups.OwnSettles`, `Groups.OwnSettlesChoices` | A member's information determines that of the whole group, at the draws from a set of states; in the second version only where the member has at least two actions. | |
| `Groups.pooledForm` | The model in which every member observes what any member observes. | A message is a move of the model; it has no construct of its own. |
| What a group cannot tell apart | `ownerInfo` by default, `groupRecall` beside it. | Neither follows from the members' information maps (`notes/groups.md`, Section 4). |
| `Ambiguity.worstValue` | The worst case with a minimum at each move of the ambiguity agent. | For quantities collected move by move only: a contribution of each move, and a factor that is not negative for what comes after it. |
| `Ambiguity.hiddenForm` | Ambiguity about a whole model: one choice at the start, stored in the state; if the models have the same information maps, no player sees it (`hiddenForm_info`). | The list of models is finite. |
| `GACObject.IsAdversarialOfPlayers` | The worst behaviour of the AI players, with the ambiguity resolved as the given profile says. | `GACObject.IsAdversarialOf` resolves the ambiguity in the worst way as well. |

## 17. The analyst's model and the AI players' models

| Definition | Meaning | Beside it, or left out |
|---|---|---|
| `InterpMap` | Three maps, for states, event types and actions, from reality to a model. Every state of reality has an image; the map may forget and need not reach every state of the model. | Maps on a part of the states only; maps of movers and information states (the believed policy is the image of the policy in force, by denotation). |
| `InterpMap.CommutesOpen`, `InterpMap.Commutes` | Exactness draw by draw and landing by landing, without policies; and for the law of one move, under given policies. | The first gives the second if the policies correspond. Models with coarser steps are macro models. |
| `ReadsAsLaw` | Each state of reality stands for a law on the states of the model; the laws of one move, the weights and the contributions are carried along, under given policies. | One model state for each real one (`InterpMap`). |
| `InterpMap.misPre`, `InterpMap.misLand` | Total variation distance between the image of reality's law and the model's law, for the draws and for the landings. | The difference in the integrand at hand, which depends on the goal (`gac_error_le_integrand`). |
| `InterpMap.Comparable` | Reality and model are well formed, and both policies are legal; terminal flags, waypoint flags and weights agree along the map, and weights lie in `[0, q]` with `q ≤ 1`. | Models with other waiting times. |
| `TwoAI.keep`, `TwoAI.most` | Two readings of "do not lower this person's power": no less than after doing nothing; no own action leaves more. | Both, side by side; the example separates them. |
| `metSum` | For one play, the sum of the numbers of the states from which its moves are made, each times the factors on the way there. | One number for all states (`errBound`). |

## 18. Open, with the default used

An open point does not hold up work: the default is used, or the variants stand side by side.

| Point | Default |
|---|---|
| Does the worst case include the ambiguity of the world, or the AI players only (ruling 69 (b) names the AI players)? | Both versions, side by side (Section 16). |
| The worst case for a count of many goals: each goal alone, or one resolution for all of them, random or sure (`notes/ambiguity.md`, Section 4)? | For an adversarial robot the library takes each goal alone at level C and one policy for the whole at level L; for the ambiguity agent no version is fixed. |
| Does a capability continue from states of the world or from beliefs, for a person who observes only part of the world? | Both recursions. |
| Is a harmful change judged on the path of long-term power as well? | No, at the points of decision only. |
| The unit of the robot's parameter `β`. | The unit of the values that the rule reads. |
| What a goal is during a wait: `HeldSplitOf`, `QuietSplitOf` or `GoalSplitOfStrict`. | All three. |
| Is (GR) an axiom or a rule for the yardstick? | An axiom, with the exact condition as a theorem. |
| Forms that end in the middle of an event. | Only completed events are steps of a prevention goal. |
| Responsibility when people outside the group choose at random. | A research question; no definition. |
| What is an exact belief after readings of probability zero (plan L9)? | Nothing is fixed there: a belief is exact if belief times total mass is the mass, which every belief meets at mass 0. The theorems hold for every convention. |
| When may a quantity be evaluated inside a model that an AI player holds (register HX-4)? | If the references between such models are well nested, counted after at least one move. Circles are fixed points and marked as such. |
| From which state is a held model read? | From its own start state. The reading from the state that holds it stands beside it (`CodeSpec.atState`). |

## 19. Coarse models and their brackets

`Trial/Levels/`.

| Definition | Meaning taken | Other readings |
|---|---|---|
| `EventGameForm.optValue` | Every step of a coarse model is read by some function of the later values: the model's own law, an input, a sub-model, or one end of a bracket. Players who optimise choose state by state, so they see the state. | Optima over policies. The two agree where every draw is made from one state (`optValue_saddle`). For a player who sees less, the minimum state by state is a lower bound for each of its policies (`optValue_le_policy`); optima on information states (ruling 65) have no theorem here. |
| `EventGameForm.coarseGamma`, `coarseMu` | For a set of terminal states, with the choices of all players who are not open given: γ is the likelihood that the set has at least, whatever the open players do; μ is the lowest bound on this likelihood that one group of open players can secure against the others. Both are taken state by state. Which players are open is an argument. | γ and μ on the tree view of a refined model; that they agree with these is not proved. |
| `StepUpdate.Sound` | New inputs of a step are functions of the later values that bound the refined step whatever these values are. | Numbers, computed for the present values. A lower one may be kept if the later values that it was computed for were lower bounds (`optValue_kept_number`). |
| `StepUpdate.accLow`, `accHigh` | Accumulation: of an old and a new lower input the larger is used, of two upper ones the smaller. | Replacement of the old input by the new one: the bracket can become wider (`not_ReplaceNarrows`). |
| `subOpt` | The value of a step from a sub-model whose players optimise, too, state by state; the later values are read where the sub-model ends. | One model spliced from the coarse model and the sub-model: not in Lean. |
| `OpenOthers.leastValue`, `.IsBehaviour` | The least value for all behaviours of others that may read all that has happened: step by step, at each state the worst that they may do. | One behaviour from a given set, the same in all steps: then the step-by-step value is only a bound from below (`not_StepwiseIsLeast`). |

## 20. Discretised and truncated models

`Levels/Discrete*.lean` in `SafeAgents/` and `Trial/`, `Measurable/Truncate*.lean` in `SafeAgents/`
and `Trial/`; `notes/error-bounds.md`.

| Definition | Meaning taken | Other readings |
|---|---|---|
| `waitValue` with `roundUp` | One event per step: every wait is rounded up to the next grid point, and the next clock starts there. So the errors add up over the events. | Only the times of the payments are rounded, so that several events may fall into one step: then one factor `e^(−ωδ)` covers the whole model [by hand]. |
| `RateLE` | Events come at a rate of at most `Λ`: at every age of the wait the event has come with at most the probability of a clock of this rate. The rate may depend on the history. | An intensity of at most `Λ` at every age: stronger, and implies it (`rateLE_of_hazard`). A mean wait of at least `1/Λ`: not enough (`not_meanWaitBound`). Events forced by a fixed time are excluded. |
| `reach`, `horizonStep`, `hazardStep` | The probability of at least `n` more events. The time left is part of the state; a hazard of the end acts as an additional discount. | |
| `PartRates`, `syncStep`, `eulerStep` | Several parts, each with its own clock: during a step the rates stay as they were at its beginning, and each part changes at most once. | In `syncStep` a part with the rate `λ` changes with the probability `1 − e^(−λδ)`, in `eulerStep` with `λδ`. In continuous time (`gen`) two parts never change at the same time. |
| `emptyCount` | A step in which nothing happens is a waypoint. This is a choice of the model, and the results say what follows from it. | Only events are waypoints: then the count does not depend on the grid (`count_without_empty`). |
| `Discretise.roundNear` | The nearest multiple of `δ`; in the middle between two of them the upper one. | Rounding up (`roundUp`). |
| `Truncate.meanEvents` | The mean number of events that still come: the sum over `n ≥ 1` of the probabilities of at least `n` events. | A bound on the mean wait (`MeanWaitBound`), which is not enough. |
| `CompactMenu` | The actions of the player form a compact space; chances, rewards and discounts are continuous in the action. States are discrete, time comes in steps. | Finite menus, whose best values tend to this one. |

## 21. Several AI players, maps, and motion

`Trial/Analyst/`, `Trial/Measurable/`; `notes/analyst.md`, `notes/measurable-layer.md`, Section 12.

| Definition | Meaning taken | Other readings |
|---|---|---|
| `Minds`, `Minds.close`, `Minds.reopen` | All memories are part of the state. A closed AI player acts by its procedure on its memory; an open one has a free policy at its moves. Closing and opening change the policy, never the model. | A new model without the closed AI player's moves. |
| `EventGameForm.leave` | The probability that play lands outside a set at least once; an end outside the set counts, the start does not. It is read at states inside the set. | Only landings before the goal count: smaller, with the same proof [by hand]. |
| `InterpMap.ComparableOn` | A map that is defined for all states but fits only at the states of a set, up to a tolerance per event. | A map that is defined on a part of the states. |
| `InterpMap.ReadsImage` | The sensor of an AI player reads nothing of reality but what its model contains. | |
| `Motion`, `Motion.Agrees` | The law of the next event (type, state before it, wait) and the expected time spent before it, both given the state. They agree if the time spent near `s` is the probability that no event has come by `s`. | Waits that depend on the action as well: then there is no such kernel on states (ruling 87). |
| `Motion.NoAccumulation` | For every time, the probability of at least `n` events up to it tends to 0. | A finite expected number of events up to every time: stronger. |
| `PowerSpec`, `Agreement` | Everything that the power quantities read besides the model; and the equality of all of them, of the laws and of the linear values in a finite and in a measurable model. | |
| `Motion.TimeConsistent` | There is a family of laws of the state at every time while no event has come, and starting anew after a cut gives the same law of the event. The family is not part of the model. | The family is a third kernel of the model. |
| `FlowModel`, `FlowModel.WF` | Between events the state follows a flow; events come with an intensity that is bounded and depends on the state; no event is forced; an event comes almost surely; the play ends at events only. | Forced events at the border of a region (guards): not in Lean. |
| `WholeLow.powerAt`, `staySum` | Power along one path, constant between its finitely many events; and the sum over the stays, each with its discount. For `ρ = 1` the integral over real time is this sum, with the unit `1/ω` (`integral_path`). | Power that changes between events; the mean over random paths. |

## 22. The pool of candidate axioms

`Trial/AxiomPool/`; plan task 3.13; ruling 120.

| Definition | Meaning taken | Other readings |
|---|---|---|
| `Pool.Course`, `Pool.Prospect` | A course of events is a finite list of stays with durations, the last one for ever; a prospect is a finite probability law of courses. | Streams with equal steps, which are the case of equal durations. |
| `Pool.LongMetric` | A metric reads a prospect and a population of lives, that is how many humans have which power in which situation, and gives a number in bits. | |
| `Pool.Exps` | One exponent for each of the three sums, all three on powers in bits; so the three orders agree if all exponents are equal, and on a population with one common life they always agree. | The exponents of the published note: there the one over chance is a factor of the one over time. |
| `Pool.Menu` | The options of one person at one choice, each a law of the outcome; the others' believed behaviour and chance are folded in. An outcome may contain the own act (`recorded`), as the waypoints of the note do. | Sets of laws; then a second copy of an option is no option. |
| `Pool.goalCount`, `Pool.noteMenu` | The person aims well: for each goal the option that serves it best. | `Pool.aimedCount`: a given behaviour for each goal. |
| `Pool.Tree` | One person's choices in a row; every landing is a waypoint with a volume and a time. | Landings that are no waypoints: their times add up. |
| `Pool.Duel`, `.against`, `.together` | A round in which one other player moves at the same time; an act of the other may be a rule for answering. The human's menu is taken against the believed behaviour of the other; a group is one player who decides for both. | The guaranteed chance, against every act of the other (`Pool.Duel.guaranteed`). |
| `Pool.AxiomSameScope` | "Power follows from the rules of the game" is read on which goals are within reach at all, for beliefs that exclude no act of the other. | The same chance for all beliefs (`Pool.AxiomRightsOnly`), which the note's metric fails. |
| `Pool.through` | An outcome behind a channel gets as its volume the sum of the volumes before the channel, each times the chance to come to it. | Volumes given anew behind the channel. |
| `Births.AxiomDeathPasses` | The dead have at most the power that they would have had alive; the others are not affected. | A number for the dead that is given in advance. |
| `Births.AxiomTradeLater` | A trade against those who are not yet born, and who would then have the power of the traders, is no better than the same trade against the own future. | "Worse": no rule considered here meets it. |
| `Pool.alone` | A human's own long-term power is the value that the metric itself gives to the world with this one human. | A summary of a life that is given apart from the metric. |
| `Pool.AxiomFairCoin`, `Pool.AxiomWeakPast`, `Pool.AxiomCrossNotBetter` | "Not worse" or "not better" where the sentence says "better" or "worse"; the note's metric meets these with equality. | The strict forms stand beside them; the note's metric fails them. |
| `Pool.AxiomWeakerFirst g` | A gain counts from `g` bits on; `g = 0` is the sentence itself. | |
| `Pool.AxiomExchangeTimes` | The length of a stay is measured as the metric discounts time. | The duration; then the note's metric fails. |
| `Pool.AxiomFutureEquity D` | The present stay lasts at most `D`, and gives up at most what every later time gains. | Any gain; then the note's metric fails for `D > 0`. |
| `Pool.AxiomKeepOpen` | "At every later time" compares two uncertain futures through one law of pairs of courses with equal times. | |
| `Pool.AxiomRewrite` | Two forms of a game are the same if their goals, with volumes, correspond and mixtures of plans attain them to the same mean degrees. | All choices written as one choice of a plan, with complete plays as outcomes (`Pool.AxiomAtOnce`), which the note's metric fails. |
| `Pool.noteMenu`, `Pool.noteActs` | The note's metric for goals that read the landing only, and for goals that read the own act and the landing, where each act has the volume 1. | |
| `Pool.AxiomFurther` | "More dissimilar" is read along a line: the second option moves away from the first. | One number of difference for all pairs (`Pool.AxiomDissimilar`). |
| `Pool.AxiomChanceFirst`, `Pool.AxiomFailure` | The result of a move of chance is a waypoint of its own; a failure is no waypoint. | `Pool.AxiomChanceHidden`, `Pool.AxiomChanceLinear`: the result is no waypoint. |
| `Pool.AxiomPrevention` | The goals are to attain, or to prevent, one single outcome, all with the volume 1. | |
| `Pool.AxiomChannel`, `.AxiomCoarser`, `.AxiomLoss`, `.AxiomNoise` | Behind a channel an outcome has the volume that the channel brings it: each outcome before it passes its volume on with the chances of the channel. | `Pool.AxiomChannelOnes`, `.AxiomCoarserOnes`: every outcome has the volume 1 on both sides; `.AxiomLossNoGoal`: to be lost belongs to no goal. |
| `Pool.AxiomSureNumber` | "Power is the number of outcomes that one can choose" is read as: one strictly increasing function of this number. | `log₂ n` itself fails: to stay is a goal too. |
| `Pool.AxiomLossMean`, `.AxiomAverage`, `.AxiomChanceSeen`, `.AxiomApart` | "Average" and "add up" hold on one fixed increasing scale of the power, the same for all situations. | On the scale of bits: `.AxiomLossMeanBits`, `.AxiomAverageBits`, `.AxiomChanceSeenBits`. |
| `Pool.AxiomRate` | The greatest rate of messages is the greatest information over all laws of the option; that these agree is a classical theorem, not proved here. | |
| `Pool.AxiomSameActs`, `.AxiomMoreActs`, `.AxiomCloseActs`, `.AxiomOverlapActs`, `.AxiomChanceMoreActs`, `.AxiomCoinPicks` | Acts keep their names: two menus are compared along a map of their acts, and two acts with the same law are two acts. | `Pool.AxiomMenuOnly`, `.AxiomMoreOptions`, `.AxiomCloseMenus`, `.AxiomOverlap`, `.AxiomChanceInclusion`, `.AxiomCoins`: a menu is a set of laws. |
| `Pool.AxiomTogether`, `.AxiomAfter`, `.AxiomAnyOrder` | The goals of two games are the pairs of a goal of each game, and to stay is a goal of each; a game that comes later is discounted from its own start. | `Pool.AxiomTogetherTree`, `.AxiomAfterTree`, `.AxiomAnyOrderTree`: the pair is one more game with joint waypoints. |
| `Pool.AxiomImpatient`, `.AxiomDelayOrder`, `.AxiomCutRound`, `.AxiomWritten` | A wait, or a record of a choice, ends at no waypoint: it is a part of the move that follows. | With a waypoint at its end: `Pool.Tree.pass`, `Pool.AxiomWrittenState`. |
| `Pool.AxiomMoreRational` | "More rational" means: no goal is attained worse. | Softer and sharper choices with one number `β`: the same for one round (`softMean_mono`), not for several (`softValue_falls`). |
| `Pool.AxiomChannelRounds` and the eleven other axioms `Pool.Axiom…Rounds` | The change of which the axiom for one round speaks may be made at any places of a game. Landings can lead to the same new landing only if the same game comes after them; after a loss nothing comes any more. | After a loss another game comes: then power can rise. |
| `Pool.Tree.ways`, `Pool.Tree.sequences`, `Pool.Tree.ends` | "The number of outcomes" of a whole game counts every landing with the way to it; "the number of options" counts the sequences of options of all lengths. | Complete plays only (`Pool.Tree.ends`) and plans: then three axioms fail for the note's metric. |
| `Pool.AxiomCoalitionWhole`, `Pool.AxiomAnnexWhole` | The power of all humans is meant, each player with the number of humans that it stands for. | The power of one player (`Pool.AxiomCoalition`). |
| `Pool.Goals.Capable`, `Pool.AxiomProduct`, `Pool.AxiomHalf` | The short list speaks of proper families of goals of which at least one can be attained; "unrelated situations" have the pairs of a goal of each as goals. | Joint waypoints only (`Pool.AxiomProductJoint`): fails for the note's metric. |
| `Pool.ToCome`, `Pool.unborn` | A birth is still to come at the evaluation; a world without it has the same players, never born, with the power `c` that is entered for those who do not live. | For one moment (`Trial/Power/BirthsMoment.lean`): a birth adds a player. |
| `Pool.AxiomNoGainReplaceTime` | The dead have at most the power that they would have had alive. | |
| `Pool.IsWaitMean` | One number sums up the pairs of a wait and a next value; a sure wait does not change it. | |
| `Pool.AxiomStretchChance`, `Pool.AxiomStretchLaws` | In the first a single stretch is sure; chance comes before and after it, and decides which stretch is replaced. In the second the stretch is a law of lists of stays, with random durations. No human alone sees a difference, whatever comes after the stretch. | |
| `Pool.AxiomFutureEquityChance` | The present stay ends after at most `D`, with a future that may depend on chance; every later situation gains. | |
| `Births.KindNumbersAxioms`, `.HasKindDivisor` | Players of several kinds, one of them the reference kind; only groups with the same number of beings of each kind are compared. The weight of a kind and a divisor, a function of all numbers, stay free. | `KindGroupAxioms`, where groups of any numbers are compared: no divisor. |
| `Births.LevelTerm`, `.termAt`, `.TermAxiom` | A critical level over time: a human who lives at both moments adds its powerlessness less a fixed amount; what those add who live at one moment only is left open. Less ranks higher. The rates `η` and `ξ` are equal. | `η ≠ ξ`: then the long-term value is not a sum over the humans. |

## 23. Active inference and satisficing

`Mind/InferenceReal*.lean` in `SafeAgents/` and `Trial/`, `Mind/Satisfice*.lean` in `SafeAgents/`
and `Trial/`; `notes/active-inference.md`, Section 7; `notes/aspiration.md`, Section 9.

| Definition | Meaning taken | Other readings |
|---|---|---|
| `CountsMoves` | The state shows how many moves the agent has made. | A counter added by memory. |
| `histEFE` | The classical expected free energy of a behaviour that remembers all moves. | Of a behaviour that reads the state only. |
| `infoWith` | The expected information of a reading about the state: entropy of the predicted reading minus its mean entropy given the state. | |
| `goalPref` | Readings in the goal weigh a factor `c` more than the others; not normalised. | Normalised weights: the same ranking of actions by the cost of one step (`efeCostAt_goalPref`). |
| `Mind.stateCostAt`, `.givenObs` | The cost of an action if the agent prefers states: the risk on the landing state plus the ambiguity; a law on states, given a perception. | Preferences about perceptions (`efeCostAt`). |
| `ExactAtDraws` | What the agent believes about the state before its move is the true law given what it knows. | |
| `SetSpec.MacroSound` | A macro set is reachable in one micro step from the macro sets that follow. | Derived from a relation between the two models: open. |
| `Aspiration.SetSpec.sure`, `.AspRule.AllPlaysIn` | The sets that some choice reaches in every branch of chance, computed backwards; every play that a rule makes possible has its total in the set. | The aspiration is met on average (`SetSpec.value`). |
| `Mind.CostTime.timeEFE` | Each cost counts by the time of its move, with a factor for each unit of time that has passed. | By the number of the move (`classicalEFE`). The two can order policies differently. |
| `Mind.BeliefError.apart`, `.meanApart` | How wrong a belief is: the sum of the differences of all weights, between 0 and 2, averaged over the moves that the agent makes. | Relative entropy, which is infinite if the belief excludes what happens. |
| `Mind.OthersSeen.merged`, `.costWithOthers` | What an agent perceives of the moves of others between two of its own moves counts for its present cost. | Only what it perceives after its own move counts. |

## 24. Families of models, and players that stand for several humans

`Trial/Levels/Family*.lean`, `Trial/Levels/Entity*.lean`; `notes/model-families.md`, Section 9;
`notes/entities.md`.

| Definition | Meaning taken | Other readings |
|---|---|---|
| `PartModel`, its exits | An exit is where the description of the model stops, not where the world stops. | |
| `PassRule` | Which link is used where, and the numbers at the blind spots, belong to the metric and not to the family. | A rule as a part of the family. |
| `PartLink` | A link carries the correspondence of the states and the entry laws; no map of players or of actions, which a linear value does not read. | |
| `ModelFamily.Consistent` | Asked of the weights and payments that the quantity reads, at every real state that a model describes. | In the mean only (`ModelFamily.ConsistentMean`); datum by datum (`AgreesAlong`, `ImageAlong`). |
| `ModelFamily.Contained` | Two-sided bounds from brackets on payments and landings; each side can be asked for alone. | |
| `EntryCount.inside`, `EntryCount.mean` | Two counts at a hand-over with a spread entry law: a goal is fixed before the entry state is known, or after. A family uses the second, the published formula. | The first, which needs the row of the kernel at the exit and not only the values at the entry states; a human who does not see the entry state (`EntryCount.unseen`). |
| `countFamily` | The yardstick `p₀` may differ from model to model; the exponent and the discount are the same in all. | |
| `StepData.ConsistentWith` | Behaviour, landing laws and durations agree at every described real state, the durations for each option and each landing state; two models are compared for one behaviour, so once for each aim. | The duration of an option as a whole, which does not suffice (`not_MarginalEnough`). |
| `Entity.StandsFor` | One player may stand for several humans if the value of the metric is the same whoever else lives. | For one given population only. |
| `Entity.Team.member` | A member's own power is read against a believed behaviour of the others. | Against the worst behaviour (`Entity.Team.sure`). |
| `Entity.RoundsWithin` | What happens in a round becomes known to all before the next one. | |
| `Entity.Covers` | The members can do together whatever their player can do: every sure plan of the player is what some sure plans of the members amount to, at the labels that occur. | Mixed plans; a condition on what each member knows (`Entity.covers_of_separate` is sufficient). |
| `Entity.LivesFor` | One life and one number of humans for all courses of events, all others and all evaluations. | For one course of events only: then the sums need agree only where it can lead. |
| `Entity.Rounds` | What others do is part of the draw of the next state; the second member is not told what the first has done. | Other players as movers of their own. |
| `Uncertain.chancesFirst` | It is uncertain which of finitely many models holds. The chance of each goal is averaged over the models with their probabilities, and the power of all is computed from these chances. | The best chance over the models; the chance in the most probable model. |
| `Uncertain.modelsLast`, `.personsLast` | A mean of the order `λ` over the models, of the power of all in each model, or of the powers of each person before all are taken together. | Means that are not of the form `−(1/λ) log₂ E 2^(−λ X)`; the least value over the models. |
| `Uncertain.AxiomEachPerson`, `.AxiomEachPersonPower` | Only the law of each person's power counts, taken alone; it does not matter who has much power in the same models as whom. | That persons may exchange their prospects. |
| `Uncertain.AxiomEachModel`, `.AxiomSameInEach` | If all have at least as much power in each model, they have at least as much; the second one is weaker: if it is `x` in each model, it is `x`. | The same for each person instead of for all together. |
| `Uncertain.AxiomOnlyChances` | Only the averaged chance of each goal of each person counts. A goal is set before one knows the model. | Goals that may depend on the model: then the count would be an average of the counts. |
| `Uncertain.TimeRule` | The rule for long-term power with finitely many situations; the discount of the wait depends only on the situation and is the same in all models. | A wait whose law depends on the next situation or on the model: then the wait says something about the model. |
| `Uncertain.AxiomLook` | An observation that tells something about the model and changes no chance of any person; `2^(−η U)` before it is the mean of its values after it. The observation is any law in each model. | The number itself instead of `2^(−η U)`; only observations that tell the model for sure. |

## 25. Power without goals

Namespace `SafeAgents.GoalFree`, `Trial/GoalFree/`; plan task 3.8 (h), rulings 121 and 122; note
`notes/goal-free.md`.

| Definition | Meaning taken | Other readings |
|---|---|---|
| `GoalFree.Situation` | What one human can bring about: finitely many outcomes with volumes and delays, and a menu of plans. | Without volumes and delays (`GoalFree.AxiomMenuOnly`). |
| `GoalFree.Situation.noise` | The volumes go through a change that nobody steers as the chances do. | |
| `GoalFree.lot` | The person sees the result of the lot before planning; it is a part of the outcome, and the results share the volumes in proportion to their chances. | The person does not see it: a mixture of the menus (`Pool.Menu.mix`). |
| `GoalFree.Situation.coin` | The outcomes, volumes and delays are those of the choice in whose place the lot stands. | Volumes halved (`GoalFree.lot`). |
| `GoalFree.Situation.andThen` | The plan for the second situation may depend on the outcome of the first. | One plan for both, made at the start. |
| `GoalFree.AxiomSeenLot` | The mean is taken on some strictly increasing scale, one for all lots. | In bits (`GoalFree.AxiomSeenLotBits`). |
| `GoalFree.courses` | The plans are the policies with a rule where to stop, the outcomes the courses of play up to the stop. | |
| `GoalFree.playTree` | A play of the goal-revelation paper as a tree: the waypoints are the states after each act, with volumes 1 and times 0; the person sees each of them. | The act as a part of the waypoint. |
| `GoalFree.goalOutlook`, `.certAt` | A goal of the goal-revelation paper as an outcome of the volume 1 that comes when the course so far makes it certain; the plans are all policies, and an act may depend on everything seen and done before. | The moment at which the course ends; or the last waypoint of a goal. |
| `GoalFree.klyubin` | The capacity of the channel from these plans to these outcomes. | Klyubin's own setting: sequences of acts chosen at the start, and the state at a fixed later time. |
| `GoalFree.regKlyubin` | The residual entropy is taken relative to the volumes, and the mean delay is charged at the rate `ζ r`. | All outcomes alike, whatever their volumes (`GoalFree.regKlyubinEmpowerment`), which depends on how finely the outcomes are described (`GoalFree.not_unsteered_menuVersion`). |
| `GoalFree.AxiomSeenLotOptions`, `GoalFree.AxiomSeenLotBits` | The mean after a lot that is seen: arithmetic or geometric, of the numbers of options `2^X`. | A mean of any order between the two (`GoalFree.AxiomSeenLotMean`). |
| `GoalFree.AxiomLotNoGain`, `GoalFree.AxiomLotNoGainOptions` | The mean over the results of the lot, weighted with their chances, is at most the value before the lot; in bits, or in numbers of options. | |
| `GoalFree.bentWorth`, `GoalFree.bentValues` | The change of the chances is measured for each plan by the relative entropy of the new law to the true one, and averaged over the plans as they are drawn. | A price for the change of the law on the outcomes as a whole. |
| `GoalFree.betweenPower` | The greatest value over the laws on the plans, in bits; the free choice between two sure outcomes of volume 1 is worth one bit, whatever the numbers `β`, `ζ` and `r`. | In the unit of individual power: divided by `ζ`. |
| `GoalFree.TellsActs` | Every waypoint records the person's own act. | Landings only: then acts with the same landing count together. |
| `GoalFree.roundsCapacity` | The play goes to its end; the discount applies once in each round to the value that follows. | With the option to stop at every place (`GoalFree.courses`); a discount inside the capabilities. |
| `GoalFree.pursuit`, `GoalFree.goalInfo` | The goal is drawn first, then a plan, with chances that depend on the goal; the observer sees the outcome and no act that it does not record. | The observer sees the acts too: then each act is a part of the outcome. |
| `GoalFree.missed` | Every outcome is a goal, drawn in proportion to its weight in the count, and pursued with the plan that is the surest for it. | |
| `GoalFree.IsPeople`, `GoalFree.alone` | A group is a list of players, each with a number of humans and one situation for all of them; the metric for one person is the value of one human alone. | A metric for one person given beforehand (`WholeAgg.AggAxioms`, on numbers). |
| `GoalFree.AxiomPeopleAlike` | Everybody has the same further situation, unrelated to the first and for each human on their own. | One further situation that all share. |
| `GoalFree.AxiomPeopleNoComp` | For some group and some number of humans the value stays bounded, whatever situation the further player has. | For all groups; with the other axioms this follows. |
| `GoalFree.AxiomVeil` | The shares of the group add up to one human in total, and the one human sees the result of the lot before planning. | The human does not see it (`Pool.Menu.mix`). |
| `GoalFree.AxiomPeopleLotNoGain` | One lot for all, seen by all before planning. | A lot for each player. |
| `GoalFree.Future` | The situations of the players in each state are data; nothing says that they fit the states that may follow. | Situations read off one model of all players. |
| `GoalFree.Prospect` | For each plan and each outcome a measure on the times; with the rest of the chance nothing comes of the plan, and the person is told nothing more. | The failure as an outcome of its own, with a volume: then it is a situation. |
| `GoalFree.Prospect.andThen` | The second prospect begins when the first outcome has come; nothing comes of the pair if one of the two fails. | The outcomes of the first part count even if the second one fails. |
| `GoalFree.Prospect.AxiomMorePlans` | A plan adds nothing if some lot over the other plans brings each outcome by each time with at least the same chance. | Only mixtures and further plans (`GoalFree.AxiomMorePlans`), as on situations. |
| `GoalFree.AxiomSinglePlans`, `.Prospect.AxiomSinglePlans` | Menus are compared plan by plan: each plan of the first has the law of one plan of the second (on prospects: it brings no outcome sooner). Nothing is said of lots among plans. | Lots among plans (`AxiomMorePlans`). |
| `GoalFree.Prospect.goOn` | A plan names for each waypoint one plan of what comes after it, whenever the waypoint is reached. | One plan for each waypoint and each moment. |
| `GoalFree.Prospect.CanStay`, `cutProspect` | One can stay if some plan surely brings, at once, one of finitely many outcomes whose volumes add up to 1, each with a chance equal to its volume; at the cut of a play that may never end stands one such outcome. | Only one outcome of volume 1: then a lot over what follows would leave the class. |
| `GoalFree.orderCapacity` | Sibson's form of the capacity of order `α`: the greatest value over the laws on the plans of `α/(α − 1) log₂ ∑_y (∑_i p_i W_i(y)^α)^(1/α)`; for `α = 1` the channel capacity. | Forms with another information of order `α` for a given law on the plans. |
| `GoalFree.MenuAxioms` | The list for Klyubin's empowerment, but after a seen lot power is a mean on some increasing scale, and it is not said on which. | `BitsAxioms`: the mean of the bits. |
| `GoalFree.menuPower` | The metrics on this list in one formula. Its number is the order `l ≤ 1` of the mean after a seen lot: the capacity of the order `1/(1 − l)`, and for `l = 1` individual power with `ζ = 1`, `r = 0`. | The order of the capacity as the number. |
| `GoalFree.powerOfOrder` | The metrics of all orders `β ≤ 1` in one formula, with `β` the order of the mean of the numbers of options after a seen lot: a greatest value over the ways to draw the plan for `0 < β < 1`, a least one for `β < 0`, and the two ends 0 and 1. | One formula for each case. |
| `GoalFree.AxiomOnlyPossible` | Power stays the same when the chances of the outcomes change, as long as the same outcomes are possible under each plan. | Only that the same outcomes are possible under some plan. |
| `GoalFree.WeightRule` | Which weights on the outcomes of a situation are admissible, with nine demands: they fit reading the outcomes differently, two situations one after the other, a choice between two, and a seen lot. The power is `−1/ρ` times `log₂` of the least sum over them. | Demands on the least sum itself, which are the axioms on options again. |
| `GoalFree.PlanWeights` | For some way to draw the plan, the weight of each outcome is at least the chance that the drawn plan is one of those that can lead to it. | Equality in the place of "at least": the least sum is the same. |
| `GoalFree.BlockWeights` | No weight is negative, and on every set of outcomes that no plan is sure to avoid the weights add up to at least 1. | The same demand only on the smallest such sets: the same weights, since none is negative. |
| `GoalFree.CostWeights` | For all costs of the outcomes that are not negative, some plan costs at most the weighted sum of the costs. A plan costs the root of order `r` of the sum of the powers of order `r` over the outcomes that it can lead to; `planCost` is this sum. | The chances of the outcomes in the cost: then not only what is possible would count. |
| `GoalFree.MixedWeights` | Weights that are at least a mean of weights whose powers of order `q` are admissible for a given rule. | Without the mean: then the weights do not fit a choice between two situations. |
| `GoalFree.betweenPossible`, `.mixedPossible` | The metrics from `CostWeights`, and those from `MixedWeights` with `BlockWeights` as the given rule; both have an exponent of at least 1 as a further number. | `1/r` as the number: then the first family goes from 1 to 0. |
| `GoalFree.OnlyPossibleMetric` | The five axioms on options, the mean of order `β` after a seen lot, only counts what is possible, and a sure outcome of volume 1 after one unit of time has the power `−s`. | The rate `r` of the published note with `ζ = 1 − 1/β` as the second number: `s = ζ r log₂ e`. |
| `GoalFree.outcomeEntropy`, `.evenEntropy` | The entropy of the outcome of one choice in bits: the greatest one over all ways to draw the plan, and the one if every plan is equally likely. | The entropy of all states on the way, or of whole paths. The entropy that is left under the best plan alone. |
| `GoalFree.reachBits`, `.planBits` | `log₂` of the number of outcomes that some plan brings with a positive chance, and of the number of plans, where two plans with the same law count twice. | Only outcomes that some plan brings for sure. Plans with the same law counted once. |
| `GoalFree.evenInfo` | The information between plan and outcome if every plan is equally likely. | Another fixed law; the best law (Klyubin's empowerment). |
| `GoalFree.meanBest` | A goal is a set of outcomes. The best chance to end in it, averaged over all sets of outcomes with equal weight. | Goals that are single outcomes; goals with a value for each outcome, drawn from another law, as in the literature (`notes/goal-free.md`, Section 17). |
| `GoalFree.prospectFamily`, `.ProspectOptionAxioms` | On prospects the metric of order `β` is a supremum over the ways to draw one of finitely many plans; the discounted chance in it has the rate `β ζ r / (1 + (ζ − 1) β)`. | |
| `GoalFree.NoLotAxioms` | The list for the family on prospects without the axiom on seen lots; the others are as in `ProspectOptionAxioms`. | |
| `GoalFree.HierClause`, `WholeLow.LowAxiomsShort` | The axiom (L2) is counted by its clauses, so the list for hierarchies has twenty conditions, of which seventeen are left. | (L2) as one axiom: then seventeen, of which two follow, and one clause of (L2). |
| `WholeCount.TimeCountClause`, `WholeMetric.TimeMetricClause` | The conditions of the list with goals are counted one by one, (L2) by its clauses: 28, of which 25 are left. | One structure for each group of axioms. |
| `ruleMetric` | The metric on hierarchies that reads the prospects of the players with a given value of groups and follows a given rule for one move. | |
| `GoalFree.WideProspect` | The outcomes are any measurable space with a σ-finite volume, and no plan reaches a set of volume 0 with a positive chance. | Single outcomes of volume 0 that a plan can reach: then the count is infinite. |
| `GoalFree.WideAxioms.seen` | The power with any number of outcomes is the supremum of the powers over all finite descriptions; a description need not cover all outcomes. | Descriptions that cover all outcomes: with an infinite volume there are none, since each set has a finite one. |
| `GoalFree.FiveOn` | The five axioms are asked of the prospects of a class, and of a construction only where its parts belong to the class. Beside them, finitely many outcomes give a real number. | All wide prospects at once: then the class is `WideProspect.Ok`. |
| `GoalFree.WideProspect.Bounded` | The volume of all outcomes together is finite, and one number bounds the densities of all plans. | Finite volume only, or bounded densities only: then the five axioms do not suffice. |
| `Hierarchy.outlook` | What a player has before them in a situation of a hierarchy: given at the edge, a lot that the player sees at a hand-over, and at a move the choice of one aim with a plan for each situation that can follow. | The player does not see the result of a hand-over: a mixture of the menus. |
| `OutlookMetric.Follows` | The power of each player reads only the prospect of this player, the power of all only the numbers of humans with the prospects, long-term power only the next move and the power now. | |
| `GoalFree.CompleteAxioms` | The list of axioms for one human alone is an argument. | One structure for each list. |
| `GoalFree.Prospect.AxiomLaterFactor` | What comes after a prospect counts by a factor `γ`, the same for all prospects. | A factor that depends on what came first, as for `GoalFree.flatPower`. |
| `GoalFree.AxiomCoinAtLeast` | A coin in the place of a choice costs at least a positive unit, and exactly the unit if and only if both situations are equally good. | `AxiomLotForChoice`: always exactly the unit. |
| `GoalFree.mixPower` | A mean with fixed weights of `ζ I_h` and the regularised version of Klyubin's empowerment. | `familyPower`, the other way to join the two; the mixture fails two of its axioms. |
| `GoalFree.MeanTimeAxioms` | A new outcome gets the average of the delays of the outcomes it comes from, weighted by their volumes and chances. | `GoalFreeAxioms`: the delay stays what it was. With averages only the metric without discounting is left. |
| `GoalFree.AxiomBetterOne`, `.bestWorth` | A choice between two situations is worth as much as the better one. | `AxiomOptionsAdd`: the options add up. |
| `GoalFree.actsFixed`, `.endMenu`, `.openLoop` | A person fixes all acts in advance; only the state at the end counts; both together give the channel of Klyubin and co-authors. | Plans that react (`play`), and outcomes that are whole courses. Each of the two differences can matter. |
| `GoalFree.coinBits` | The relative entropy of two coins; with it the bound on what an observer learns about goals that overlap is sharp. | `Rev`, for goals that exclude each other and are equally likely. |
