# Notes

Notes written in Stage 0 from the inspection of the sources. Each rests on reports that a second
reader checked against the sources.

| File | Content |
|---|---|
| `materials.md` | how the background materials fit together: the overview; start here |
| `discrepancies.md` | register of the discrepancies found between the plan and the sources, each with a resolution |
| `questions.md` | questions for the user, in classes A (needed at Checkpoint 0) to E (possible errors in the sources) |
| `normalisation.md` | the proposed normalisation of the EMPO scales and its consequences |
| `power-axiomatics.md` | draft: the work plan for the axiomatics of the power strand (statements in Stage 2, task 2.1; proofs in Phase A of Stage 3), axioms not in the paper, findings (the (C3)/(I7) conflict), the path of generalisation, operations; candidates last |
| `what-belongs-where.md` | review of 3 December 2026 at the user's request: what belongs to the world model, to the model of the agents, to a metric and to a preference model; the user's rulings of that day, the sorting, the proposed designs for time and behaviour, the passages found, four open questions; a record, not a decision |
| `model-design.md` | specification, Version 2.1 (4 December 2026), for the user's review, of the batch that applies rulings 1 to 25 of `what-belongs-where.md`: who holds what; what a model contains; time (a law of the duration for each move, real time, one discount rate for each place where a metric discounts, a weight for each move); joint policies that read the tuple of information states; the importance measure; goals of every kind and aims; the modeller's record of the other players, with the two believed behaviours π_H(g_h) and π⁰_H and the candidate metrics written with them; what an evaluation takes (inputs at blind spots, at a skipped step a replacement of the step; the belief about the present state; ambiguity); the abstract objects, the first domain and the operations; models of partial scope; the batch, the open choices, one question and two readings for the user; what changed since Version 1 and since Version 2, finding by finding. Its Lean snippets are compiled in scratch files in private storage; nothing in it is applied |
| `model-families.md` | working note, on paper only: what a robot holds when it has several models of partial scope (models, links between them, inputs at blind spots); the user's example of two levels worked through; and a fine model beneath one coarse step, with two routes that were checked to agree with exact arithmetic; two models neither of which contains the other (the joined system, when it is well posed, when the two models give one value on the overlap); "consistent" and "contained" datum by datum; a test that the single-level types of `model-design.md` suffice; no hierarchy is designed and nothing is applied |
| `revealing-goals.md` | the goal-revelation paper and its Lean development: digest, points of contact, and how it is taken over (the copy `RevealingGoals/`, plan task 3.10; task 3.8 (h)) |
| `gametheory.md` | the external library GameTheory: what it formalises, how to connect to it (plan task 0.2) |
| `responsibility_theory.md` | the existing responsibility library: inventory, way of reuse, the tree view (plan task 0.3) |

The user allowed their publication on 3 December 2026 (question A4 in `questions.md`). Passages that
described the state of a paper were reworded first. The notes cite reports of Stage 0 that are kept
in private storage; the citations are kept as provenance. The notes of Stage 0 use the module names
of plan Version 2 (`Views/SG`, `Views/EFG`, `Views/Macro`, `Hierarchy/`, `Agents/`, `Instances/`,
`Goals/`); plan Section 7.3 gives the current names, all under `Models/` (`Instances/` is
`Models/Flows` there: a specific model is not called an instance, plan Section 4.7).
