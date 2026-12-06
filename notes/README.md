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
| `model-design-summary.md` | an introduction to `model-design.md`, Version 2.3, for a reader new to the project, to be read first (ruling 31 (b)); rewritten from scratch on 6 December 2026: purpose and picture; one world model built up piece by piece; what a world model leaves out; goals; the modeller's beliefs about behaviour; several models of one modeller; metrics in general; the paper's equations (1) to (5); candidates and axioms, with truncation, refinement, the value below the target and the theorem on ρ; who is counted; status (rulings, readings, proposals, the three questions for the user); a glossary. One running example throughout (a house with a kitchen, a hall and a garden door, a human, a robot and the wind); every statement marked as ruled, reading, proposal or open; no Lean code; the mathematics is written in LaTeX between `$…$` and `$$…$$`, which GitHub renders |
| `model-design.md` | specification, Version 2.3 (5 December 2026), for the user's review, of the batch that applies rulings 1 to 31 of `what-belongs-where.md`: who holds what; what a model contains; time (a law of the duration for each move, real time, discount rates only in metrics, a weight for each move); joint policies that read the tuple of information states; the importance measure; goals of every kind and aims; the modeller's record of the other players, with the two believed behaviours π_H(g_h) and π⁰_H, the paper's setting as a named property and the candidate metrics written with them; who is counted, per candidate; what an evaluation takes (numbers at blind spots in the form of each candidate, with the replacement candidate; the belief about the present state; ambiguity); the abstract objects, the first domain and the operations; the axioms of truncation and refinement, with the theorem that truncation holds for the candidate metric exactly when ρ ∈ {0, 1}; where the note fixes how a metric behaves; models of partial scope; the batch, the open choices and three questions for the user; what changed since Versions 1, 2, 2.1 and 2.2. Its Lean snippets are compiled in scratch files in private storage; nothing in it is applied |
| `model-families.md` | working note, on paper only: what a robot holds when it has several models of partial scope (models, links between them, numbers at blind spots); the user's example of two levels worked through; and a fine model beneath one coarse step, with two routes that were checked to agree with exact arithmetic, and the splice convention for waypoint flags; two models neither of which contains the other (the joined system, when it is well posed, when the two models give one value on the overlap); "consistent" and "contained" datum by datum; a test that the single-level types of `model-design.md` suffice; no hierarchy is designed and nothing is applied |
| `revealing-goals.md` | the goal-revelation paper and its Lean development: digest, points of contact, and how it is taken over (the copy `RevealingGoals/`, plan task 3.10; task 3.8 (h)) |
| `gametheory.md` | the external library GameTheory: what it formalises, how to connect to it (plan task 0.2) |
| `responsibility_theory.md` | the existing responsibility library: inventory, way of reuse, the tree view (plan task 0.3) |

The user allowed their publication on 3 December 2026 (question A4 in `questions.md`). Passages that
described the state of a paper were reworded first. The notes cite reports of Stage 0 that are kept
in private storage; the citations are kept as provenance. The notes of Stage 0 use the module names
of plan Version 2 (`Views/SG`, `Views/EFG`, `Views/Macro`, `Hierarchy/`, `Agents/`, `Instances/`,
`Goals/`); plan Section 7.3 gives the current names, all under `Models/` (`Instances/` is
`Models/Flows` there: a specific model is not called an instance, plan Section 4.7).
