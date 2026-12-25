# Ambiguity: when only a set of probabilities is known (plan task 4.6)

*Status: 25 December 2026.  Definitions and theorems in `Trial/Ambiguity/` and
`Trial/Power/AdversaryPlayers.lean`, for the user's review (plan rule 37).  Everything below that
names a theorem is proved in Lean; what is argued by hand says so.*

A model has an **ambiguity agent** if some transitions are known only up to a set of probability
distributions.  This agent chooses; there is no probability over its choices.  A **resolution** is
one way to make all its choices.  A cautious evaluation takes the least value over the resolutions.
Three questions decide what this means: is each choice made anew at each state, or is there one
unknown fact behind all of them; does the choice come before or after what an agent does; and is the
least value taken for each goal alone or for all goals together?

## 1. Choices made anew at each state

Fix the policies of all other movers, and let the quantity be **collected move by move**: each move
`m` contributes `c(m)`, and what comes after it counts with the factor `κ(m) ≥ 0`.  This covers the
discounted probability to reach a goal and the probability of an event at the end.  Its value under
a policy is the mean of a total of the history (`expect_pathTotal`), so it is linear in the path
law; not every mean of a function of the history has this form.  Let

    v(x) = E over the draw (e, y) at x of   min over a of q(a)    if the ambiguity agent moves at e,
                                            mean over a of q(a)   otherwise,
    q(a) = E over the landing state x' of   c(m) + κ(m) · v(x'),

plus the given value at terminal states (`worstValue`, `worstValue_eq`).

**Theorem** (`isLeast_worstValue_hist`, `isLeast_worstValue`).  `v(x)` is the least value over all
resolutions, whether they may depend on the whole history or only on the state.  One resolution that
makes a sure choice at every state attains it from all states at once (`exists_worst_resolution`),
and if the ambiguity agent observes the state, this is a policy of it in the sense of the model
(`exists_worst_profile`).

The three statements on resolutions that read only the state have one hypothesis more: `c` and `κ`
do not depend on the state from which a draw of the ambiguity agent came.  The form of the quantity
matters: for events that are read off the whole history, whose probability is linear in the path
law too, a resolution that depends on the history can do more (`not_PerDrawAttains`, task 4.1).

## 2. One unknown fact behind everything

Let `F ϑ`, for `ϑ` in a finite list, be models with the same states and information maps and with
different laws.  One of them is right, and nobody knows which.  The **modified model**
(`hiddenForm`) has one ambiguity move more, at its start: the ambiguity agent chooses `ϑ`, the
choice is stored in the state, and no information state of a player shows it (`hiddenForm_info`).
It is well formed if the models are and the list is non-empty and without repetitions
(`hiddenForm_wf`).

* **Theorem** (`hidden_pathLaw_sure`).  For a sure choice of `ϑ`, and policies that do not read `ϑ`,
  the path law is that of `F ϑ`, with the first move in front.  So every metric that is a function
  of the path law, linear or not, has the value that it has in `F ϑ`.
* **Theorem** (`hidden_expect`).  For a random choice, means are the means of the means in the
  models.
* **Theorem** (`hidden_isLeast`, `hidden_core_isLeast`).  For the mean of one function of the
  history (any quantity that is linear in the path law) the least value over all choices, random or
  not, is the least value over the models.  To know it, evaluate each model once.

So no second kind of ambiguity is needed in the core: Section 1 and Section 2 differ in *where* the
ambiguity moves are.  They are different models with different values, as the next example shows.

## 3. A policy that is best now need not be best later

**One of two boxes holds a prize; nobody knows which.**  A fair coin leads the agent to the first or
to the second box.  At the first it may open the box, or take a lottery that gives the prize with
probability 1/3.  The second box is opened.  Let `r` be the probability of opening the first box.
Guaranteed probabilities of the prize (`Trial/Ambiguity/RobustEx.lean`; exact fractions, all
policies):

| | formula | open (`r = 1`) | lottery (`r = 0`) |
|---|---|---|---|
| from the start (`guaranteed_start`) | (1 + 2r)/6 | 1/2 | 1/6 |
| from the first box (`guaranteed_left`) | (1 − r)/3 | 0 | 1/3 |
| from the start, prize placed anew at each box (`each_start`) | (1 − r)/6 | 0 | 1/6 |

* **No policy is best from both states** (`no_policy_best_at_both`).  Before the coin, opening is a
  sure hedge: one of the two boxes is the right one.  At the first box the hedge is gone.
* The third row is the recursion of Section 1.  It answers another question, what happens if nature
  may decide at each box, and it is largest for the other policy.
* The first row is the least value in the modified model (`guaranteed_isLeast`).

With one probability instead of a set, a policy that is best from the start stays best at the states
it reaches (by hand; a standard fact).  For general sets of models it is NP-hard to find a policy
with the largest guarantee (Wiesemann et al. 2013, cited in the plan).

## 4. Many goals: three versions of the worst case

A power metric counts many goals, for example `∑_g C_g^ζ`.  Under ambiguity there are three
versions, and they give three numbers.  In the example of Section 3 with the policy "open", the two
goals "prize from the first box" and "prize from the second box", and `ζ = 2`
(`Trial/Ambiguity/PowerEx.lean`, `three_versions`):

| version | formula | value |
|---|---|---|
| each goal against its own worst case | ∑_g (min_q C_g)^ζ | 0 |
| one resolution for all goals, random choices allowed | min_q ∑_g C_g^ζ | 1/8 |
| one sure resolution for all goals | min_ϑ ∑_g C_g^ζ | 1/4 |

For `ζ = 1` the last two agree, since the sum is linear (`hidden_isLeast`).  The first never exceeds
the second, and the second never exceeds the third (by hand: monotone sums; fewer resolutions).

The library has the same distinction for an adversarial robot: at level C a minimum for each goal
(`RoundGACObject.IsAdversarialOf`), at level L one worst policy for the whole aggregation
(`RoundLPObject.IsAdversarialOf`).

## 5. Responsibility

A measure of responsibility compares what was done with what could have been done, position by
position.  So it is not a function of the path law of one profile, linear or not, and Section 2 says
nothing about it.  Two pairs of models, computed on the tree views of event game forms
(`Trial/Ambiguity/ForwardEx.lean`):

**Moving an ambiguity before a choice.**  An agent chooses; after the first action an ambiguity
decides whether the outcome is undesired.  Now let the ambiguity come first, hidden from the agent.
Backward responsibility at the undesired outcome:

| variant of the responsibility paper | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| ambiguity after the choice (`late_values`) | 0 | 0 | 1 | 1 | 1 |
| ambiguity first, hidden (`early_values`) | 1 | 1 | 1 | 1 | 1 |

For the variants 2 to 4 with the group-information model `ownerInfo` the values never change; this
is the axiom (IAT) of the library `responsibility_theory`, proved there for all trees.

**An ambiguity that can react to the choice.**  If an ambiguity decides after each action anew,
variant 3 (the risk taken) is 1 after the choice; if one hidden ambiguity at the start decides for
both actions at once, it is 0 (`react_values`, `common_values`).  So a hidden choice at the start
stands for a reacting ambiguity only if it chooses a whole rule "what happens after which action".

## 6. The worst case over whom?

The library's adversarial basis of a capability (`GACObject.IsAdversarialOf`) takes the least value
over all profiles, the ambiguity agent's part included.  `GACObject.IsAdversarialOfPlayers` keeps
that part and takes the least value over the AI players' policies only.  Without an ambiguity agent
they are the same (`valuesKeeping_eq`); the first is at most the second (`adversarial_le_players`)
and equals it at the ambiguity agent's worst policy (`adversarial_is_players_at_worst`); in an
example they are 0 and 1 (`versions_differ`).  Both stand side by side.

## 7. For decision 5

Decision 5 (ambiguity as moves of an ambiguity agent; ambiguity over trajectories as one hidden move
at the start) stands the tests of this task for fixed policies.  Two things do not follow from it:
the version of Section 4, which is part of the definition of a metric, and for responsibility the
place of the ambiguity move, which is part of the model (Section 5).

## 8. Left open

* Infinite families of models, and sets of distributions that are not polytopes.  (For a polytope,
  take the extreme points as the models: by hand.)
* If the ambiguity is resolved anew at each state, the first version of Section 4 is computed by the
  recursion of Section 1, goal by goal.  We know no recursion for the second and the third version.
* Which axioms separate the three versions of Section 4.
