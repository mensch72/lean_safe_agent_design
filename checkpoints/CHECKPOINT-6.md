# Checkpoint 6: hierarchies of models

25 December 2026. *Status: the two mathematical criteria are met in the trial, and the claims audit
is done (Section 8). The tasks 6.1, models of partial scope, and 6.6, entities as players, are no
criteria and are still to be done; decision 14 does not freeze before 6.1 (Section 5).*

## 1. The criteria, one by one

The criteria are those of `plan.md`, paragraph "*Checkpoint 6*". "Met (trial)" means: proved in
Lean, without `sorry`, with the standard axioms only, in `Trial/`.

| Criterion | State | Files in `Trial/Levels/` |
|---|---|---|
| an exactness theorem (6.2) | met (trial), for linear metrics | `Hierarchy*.lean` |
| at least one error bound (6.3) | met (trial), for a fixed policy | `Discrete*.lean` |
| a claims audit; this note | met | Section 8 |

## 2. The exactness theorem

In a macro model one player chooses *options*, fine policies that run until play enters another cell
or ends. A metric reads such a coarse step through two *inputs*: what it collects while the option
runs, and the discounted law of where it ends, as means over the fine states of the coarse state.

**Theorem** (`linValueRepl_macro_options`, `HierarchyOptionsExact.lean`). For every linear metric
and every policy over options, the coarse value at the image of a fine state `y` is the value at `y`
in the fine model in which the chosen option is remembered and runs to its end. Hypotheses:

* the number of events is bounded in both models, and all policies choose from the menus;
* `y` lies in a set of fine states from which every option ends in this set again, and there the
  inputs are the fine data: the mean over the cell is what holds at the state (`InputsAgree`). This
  is so if the metric sees the same steps from all states of a cell (`InputsAgree.of_lump`), or if
  each state of the set has a coarse state of its own (`InputsAgree.of_pure`).

*On average* (`linValueRepl_macro_mean`, `HierarchyOptionsMean.lean`). Where the data differ within
a cell, the coarse value is the mean of the fine values, if every option ends in the weights of the
cells that it reaches (`CellsKept`).

*Example* (`BldgExample`, three rooms with two positions in each). The coarse value and both fine
values are 5/64 (`mixed_exact`, `mixed_value`). If the discount depends on the position, the fine
values are −57/512 and −121/1024, and the coarse value is their mean, −235/2048 (`mixed_disc_mean`).

*Scope.* The theorem is about policies over options only, and the running option must be remembered:
the policy that draws one anew in every round has the value 7/64 (`anew_value`). The trajectory
count of a macro model has no theorem; there are lemmas on linear systems (`aggregation`) and an
example in which the coarse system overstates the count (`SafeAgents/Examples/Lumping.lean`).

## 3. Error bounds for steps of length `δ`, for a fixed policy (`notes/error-bounds.md`)

* *One event per step, its time rounded up* (`waitValue_roundUp_mem`, `DiscreteModel.lean`). With
  payments on entering states, none negative, a discount rate `ω`, at most `n` events and any laws
  of the waits, the value `V` falls by at most `n ω δ V`.
* *Several clocks, drawn at once in a step* (`value_sync_le`, `DiscreteClocks.lean`). Finitely many
  states, total rate at most `Λ`, a function of range `R` of the state at a time `T = k δ`: the
  error is at most `R T Λ² δ / 2`. The order `δ` is attained (`seat_order`).
* *No bound `A δ`* for a power count that counts empty steps as waypoints (`not_countStepError`).

## 4. Brackets and updates (6.4, 6.5)

A step that the coarse model leaves open is read by a function of the later values; a bracket is a
lower and an upper such function. γ is the likelihood that a set of outcomes has at least, whatever
the open players do; μ is the lowest bound on it that a group can secure against the others.

* Lower and upper readings give lower and upper values of γ and μ at every state and after every
  option (`coarse_gamma_mu_bracket`); differences are not fixed (`not_RangesDetermineDifference`).
* γ and μ are taken state by state. If every draw is made from one state, they are optima over state
  policies (`isLeast_coarseGamma`, `isLeast_coarseMu`). For players who see less than the state,
  only this is proved: a minimum state by state is a lower bound (`optValue_le_policy`).
* If the policy inside the finer model of a step is fixed, the input computed from it gives the
  refined value at every coarse state (`optValue_subInput`).
* Replacing a kept input by a new one can lower a lower bound, from −1/2 to −11/5
  (`not_ReplaceNarrows`). If both are kept and the tighter one is used, no refinement widens a
  bracket, for monotone inputs that hold for all later values (`accumulate_bracket`).

## 5. What freezes: three points, settled with defaults, for objection (ruling 117)

* *Decision 14, levels and maps*, is to freeze at this stage. Rulings 11 and 13 to 16 ask for a new
  design first: models that overlap in parts of reality only (task 6.1). So this part stays open.
* Brackets follow the current draft on nested models; the older one gives the counterexample (C21).
* γ and μ are bracketed, not the degrees of responsibility (C24).

## 6. Definitions to review (`notes/definitions-settled.md`, Sections 4, 19 and 20)

* `MacroSpec`: who chooses options, what they do, which cells end them; given weights in each cell.
* `optionForm`, `optionMemory`: choosing an option is a move that takes no time; or the running
  option is a part of the state.
* `roundUp`, `syncStep`: an event is dated to the end of its step; in a step every part changes at
  most once, with the rates of the beginning of the step.
* `StepReading`, `optValue`: how each step is read; values with optima taken state by state.
* `StepUpdate.Sound`: a new input is a bound whatever the later values are.

## 7. What is left

6.1 and 6.6 have a first round since the evening of 25 December (`Trial/Levels/Family*.lean`,
`Trial/Levels/Entity*.lean`; what is open there stands in the plan). 6.2: the count of a macro
model; one-sided bounds. 6.3: payments over time with several clocks; optimal policies. 6.4: γ and μ
on information states (ruling 65), and their identity with those of the tree view. 6.5: one model
spliced from the coarse and the finer one. Question C23, power metrics under ambiguity. The review
of the definitions, and the move to the library.

## 8. Claims audit (rule 34)

One audit covers the Checkpoints 6, 7 and 8: about 435 claims (an estimate) in five notes, the plan,
the list of definitions and two drafts of checkpoint notes, compared with the Lean statements.

| Kind | wrong, too strong | hypothesis missing | out of date | incomplete | unclear etc. | all |
|---|---|---|---|---|---|---|
| Number | 3 | 32 | 10 | 15 | 9 | 69 |

The corrections are applied with this note. The gravest here: refined inputs were called exact, but
the policy inside the finer model must be fixed. No error was found in a Lean statement. Not
audited: proofs, docstrings, the older parts of the notes.
