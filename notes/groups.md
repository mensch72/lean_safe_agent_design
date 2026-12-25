# Groups of agents: what a group knows (plan task 4.7)

*Status: 25 December 2026.  Definitions and theorems in `Trial/Groups/`, for the user's review (plan
rule 37).  Everything below that names a theorem is proved in Lean; what is argued by hand says so.*

## 1. Three notions that are easily confused

1. **What the members do.**  A group's strategy is the tuple of its members' policies.  Each policy
   reads only the information state of its owner (`ReadsOwn`; the same as "lift of a profile",
   `readsOwn_iff`).  This is decision 9 of the plan.
2. **What the members could do if they shared everything.**  A *pooled* strategy reads the tuple of
   all members' information states (`StatePolicy.ReadsInfo`).  Every tuple is a pooled strategy
   (`ReadsOwn.readsInfo`), and in general not conversely.  The library uses pooled strategies for
   the behaviour that a modeller *believes* of other players, which may be correlated (ruling 4).
3. **What a group "cannot tell apart" when its responsibility is assessed.**  This is a parameter
   of the responsibility measure, with two models in the library `responsibility_theory`
   (Section 4).

Nothing is shared by assumption.  Sharing is a move of the model: a message that writes something
into another member's memory.

## 2. When pooling adds nothing

**Theorem** (`pooling_adds_nothing_iff`).  Let `G` be a well-formed model and `J` a group.  Every
pooled strategy of `J` is a tuple of policies, at the draws of the model (from all its states,
reachable or not), exactly if

> whenever a member `i ∈ J` moves in the same information state at two draws of the same event
> type, with at least two actions to choose from, every member of `J` is in the same information
> state at both.

In words: whoever has a real choice knows what the others know.

**Theorem** (`exists_tuple_of_settled`).  Let `σ` be a pooled strategy and `P` a set of states that
`σ` does not leave.  If the condition holds at all draws from `P`, also at those that leave only one
action (`OwnSettles`), there is a tuple with the path law of `σ` from every state in `P`, the
policies of all other movers being the same.  So every metric that is a function of the path law
has the same value there.

This is the statement about messages: whatever the moves of a model are that carry information, only
what the members know when they move matters.  Nothing is said about costs or truthfulness of
messages; both belong to the model and to the strategies (question C20).

**Pooling is a property of the model** (`pooledForm`, `readsOwn_pooledForm_iff`,
`pooledForm_step`).  Let every member observe what any member observes.  The tuples of this model
are the pooled strategies of the original one, with the same moves.  So no second notion of strategy
is needed: a claim about pooled strategies is a claim about tuples in another model.

## 3. Example: two people and a coin

A fair coin is drawn; only the first member sees it; both choose a side.  The goal is that both
choose the side of the coin.  (`Trial/Groups/PoolingEx.lean`; exact fractions.)

| model | pooled strategies | tuples |
|---|---|---|
| without a message | 1 (`pooled_value`) | at most 1/2, random or not (`tuple_value_le`); attained |
| with one message of the first member | 1 | 1 (`tuple_value_msg`) |

The bound 1/2: let `p_c` be the probability that the first member chooses the side of the coin `c`,
and `r` the probability that the second one chooses heads.  The goal has probability
`½ p_heads r + ½ p_tails (1 − r) ≤ ½ r + ½ (1 − r) = ½`.

With the message, every pooled strategy in which the first member tells the coin and then chooses a
side as a function of the coin has the path law of a tuple (`exists_tuple_of_report`).  But pooling
still adds strategies (`pooling_adds_strategies`): the second member never sees the *side* that the
first one chose, so only a pooled strategy can react to it.  Here this is worth nothing.  Hence for
a single goal the condition of Section 2 is sufficient and not necessary.

## 4. Responsibility: what a group cannot tell apart

The tree of the responsibility library stores the information of the member who moves, and of nobody
else.  Two models of a group's ignorance are on offer, and a measure takes one of them as an
argument:

* `ownerInfo` (default; the model of the responsibility paper): the information set of the member
  who moves;
* `groupRecall`: of this set, only the positions with the same earlier actions of the group's
  members.

They give different numbers (`Trial/Groups/GroupInfoEx.lean`, on a model in event form and its tree
view).  Agent `j` chooses the state of the climate; agent `i`, who does not see it, heats or does
not heat; two of the four outcomes are bad.  For the group `{i, j}` and the variants 2 and 4 of the
responsibility paper:

| | at the two bad outcomes | at the two other outcomes |
|---|---|---|
| `ownerInfo` | 0 | 0 |
| `groupRecall` | 1 | 0 |

With `ownerInfo` the group's choice at `i`'s move is compared over both states of the climate, since
`i` could not tell them apart; with `groupRecall` only over the state that `j` did choose, although
`i` was never told.  Neither reading follows from the members' information maps, and neither is a
model of messages.

## 5. For decision 9

Decision 9 (information maps per agent; sharing only through explicit message actions) stands the
tests of this task: both notions of strategy are definable on the frozen core, their difference is
characterised, and messages need no new construct.  The group-information model stays a parameter of
the responsibility measures.

## 6. Left open

* A converse of Section 2 for values: for which sets of goals does "pooling is worth nothing" force
  the condition? For a single goal it does not (Section 3).
* Whether `groupRecall` on a model equals `ownerInfo` on the model in which the members see each
  other's actions. It does in the example of Section 4 (by hand: `i` then has two information sets
  of one node each).
