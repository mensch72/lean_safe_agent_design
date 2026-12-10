# How the background materials fit together

Stage 0 overview note for `plan.md` (Version 1, 1 December 2026). A reader starts here. Four annexes
hold the detail, and this note agrees with them.

| Annex | Content | Cited here by |
|---|---|---|
| `discrepancies.md` | register of 122 discrepancies between the plan and the sources, each with a resolution | entry ids: S3-1, CO-1, GO-2, EM-1, ST-3, HX-1, DR-1, WP-1, RU-1, … |
| `names.md` (draft of `NAMES.md`) | terms, symbols and Lean names | "names file" |
| `normalisation.md` | the proposed normalisation of the EMPO scales | "normalisation note" |
| `questions.md` | 83 questions for the user from Stage 0, in classes A to E, and four added in Stage 2 (B9 to B12) | ids: A1, B3, C11, D7, E4, … |

Other references. "brief F3" and "brief C28" are fixed point F3 and constraint C28 of the design
brief for the core (plan task 0.5; F1 to F13, C1 to C34). A bare id such as C11 is a question. Ids
such as `lit-traj-D3` and `rt-core-M2` are rows and missed points of the sixteen Stage 0 reports.
Each report was checked by a second reader; where the check corrected a report, the corrected form
is used. `plan:n` is line n of `plan.md`.

**Rule of maturity (the user's instruction).** Two materials are mature and are not changed without
very good reason: the responsibility material (Heitzig and Hiller 2020; the Lean library
`responsibility_theory`) and the designated mature version of the EMPO paper (Heitzig and Potham
2026). They win over everything else. All other materials, the plan included, are less mature. Where
these disagree, the most coherent reading is chosen and the reason is given (Section 3).

**Status.** Nothing in this note is a Lean theorem, and no Lean was run for it. Statements about the
sources are those of the reports and annexes; Section 8 names the lines that were opened again.

**After the user's rulings of 3 to 10 December 2026** (`what-belongs-where.md`, Section 1; applied
to the plan and to the code with the batch of 9 and 10 December 2026, plan Section 1.6). This note
stays as it was written at Stage 0. What it says on five matters is overtaken, and the rows of
Sections 3, 5 and 6 that are concerned are marked:

- the aiming map and the "stepwise hypothesis" (finding 2; Sections 3, 5, 6 and 8): the believed
  joint behaviour for each aim is a field of the modeller's record, and the hypothesis is the named
  Assumption T, "one target at a time" (ruling 19);
- the average over the other humans' goals and the goal-averaging measure (Sections 3, 5 and 7):
  there is none; the two believed behaviours π_H(g_h) and π⁰_H are given directly, and the weight of
  a goal is its volume (rulings 3, 4, 12 and 22);
- annotations of a coarse step or of a level (finding 3 (ii); Section 7): they are inputs of a
  metric at the blind spots of a model and are held next to the metric (ruling 16);
- per-rate data and "rate 0" (Sections 5 and 6): a game form stores the laws of the waiting times
  and no discount, and "rate 0" reads "the weight 1 on every move" (rulings 1, 7 and 20);
- nested models and question C22 (finding 7; Sections 3 and 7): models of partial scope must be
  natively possible, and the hierarchy is designed anew at Stage 6 (rulings 11 and 13 to 16).

## 1. The materials

| Material | Status and maturity | What it defines | Plan sections and stages that rest on it | How far the framework follows it |
|---|---|---|---|---|
| EMPO paper (Heitzig and Potham 2026) | Mature; not changed. An earlier long version serves for comparison only. | A finite acyclic stochastic game form with terminal states; goals as sets of states, attained at the first visit; goal-attainment capability (1), individual power (2), present aggregate power (3), trajectory-specific and long-term power (4), the Bellman equation (7) for ρ = 1, the action value Q_r and the Boltzmann policy (5); axioms and Props 2, 4, 5, 6, which fix each form up to a constant λ; Cor. 1; examples (Props 7 to 10). | Sections 3.3, 5.5, 5.6; decisions 2, 6, 7, 10, 13; R8; task 2.1; Stage 3. | Completely: symbols and equations are kept and stay provable word for word. Limits: the embedding assumes a product of per-human policies (EM-3); cyclic examples are cut (CO-2; E5); four passages need the user's reading (E1 to E4). The normalised scale is a second reading of the same objects (Section 4). |
| Trajectory-power note | Less mature: a working note. Whether the copy at hand is current is not established (S3-8). | A model for one human: measurable states, an importance measure Ψ and a precision p₀, events in continuous time, an aiming map, the discounted hitting function q^ω, the weight (Ψ(A)/p₀)^(1−ζ) forced by (W1) and (W2), the count kernel K and V = 1 + KV with I_h = ld V; exact elimination; exact aggregation (unresolvability, strong lumpability); bounds; flows with threshold events. | Decision 1; Sections 5.3 to 5.5, 5.8; tasks 1.5, 1.6, 2.12, 3.2, 3.4, 6.2, 7.3. | The count, its kernel, the weights, elimination and both aggregation notions as the note has them (GO-2, CO-11). Not followed: the stationary example is reproduced only up to an event cut (CO-2); the human model stays the paper's (EM-2); one joint model, not one per human (B4); the section on the value of information is left out (D17). |
| Steerability note and short paper | Less mature. The two agree in all shared formulas; where the wording differs the note is followed (E15). | Two settings. A strategic form with behaviour cells: capabilities p and q, S_r⁺, S_r, the fleet aggregates F and F⁰, links to human power. A layered sequential model for one robot: trajectory prevention goals, C^g(s), S_r(s), the recursion R_e, the worst-path product M(s). No discounting. | Sections 4.4, 5.4, 5.5, 5.7; decisions 7, 10; tasks 2.2, 2.13, 4.5. | The formula for S_r and the kernel of R_e symbol by symbol. The description changes: R_e is a bound, not the steerability (ST-1); equation (11) holds under a hypothesis (ST-2); F is the default aggregate and its axiomatic characterisation counts as unproved (ST-8; E14). |
| Dynamic-consistency note | Least mature: by its own description a sketch in which nothing is proved (RW-3). Its script reproduces. | Three small trees for the power-law policy; the log-free quantities X_h, c, D, q; the finding that the policy anticipates itself but would bind its later selves, for three reasons; a linear reading of the hedge against corruption. | Decisions 2, 13; Section 5.6; tasks 2.12, 3.6, 3.7, 5.6. | As a source of exact examples and of one counterexample (Tree 1), not of theorems. Linearity at ρ = 1 is cited from the paper (S3-7). Its tie rule and its goal average become defaults (EM-6; C1). Its reading of the hedge is a working definition only (EM-1). |
| Responsibility paper (Heitzig and Hiller 2020, "H&H") and the library `responsibility_theory` | Mature. Library: 342 modules, about 125,000 lines, a generic ordered field, no `sorry`, no added axioms; read at commit `3b9918d`. | Paper: finite trees with decision, chance, ambiguity and outcome nodes; information sets; pure group strategies; scenarios; a set ε of undesired outcomes; backward- and forward-looking measures built from the likelihood of ε. Library: the tree type `GTree S O K`, well-formedness `GTree.WF`, the measures named by operator strings (`clbodm`, `lbods`, `quwods`, `odquws`, `odquwns` for H&H's variants 0 to 4; `odrsuw`, `eodpsuw`, `eodpsuw_t`), axioms as predicates, two group-information models, recall predicates. | Sections 5.2, 5.7, 8.6; decisions 3, 5, 8, 9; L1, L7, L8; tasks 0.3, 0.4, 2.3, 4.1 to 4.4, 4.6 to 4.8, 6.4, 6.6. | Completely and unchanged, by import. The framework adapts to its conventions (ST-3, ST-4, ST-6, DR-5). Where printed forms of the paper and the library differ, the library's values are used (E11). |
| Aspiration paper (Dima et al. 2025) | Not one of the two mature sources. Its main guarantee is stated in prose, with differing hypotheses (E18). | One agent in a finite, acyclic, fully observed, undiscounted Markov decision process with a vector-valued evaluation function; feasibility sets; aspiration sets and their propagation; Lemma 1 (pure Markov policies generate the feasibility set), Lemma 2, two cost propositions. | Sections 5.6 (constraint L ≥ ℓ), 5.11 (extension point B); decision 13; tasks 2.8, 9.2, 9.3. | The recursion, Lemma 1 and the guarantee, restated by the project: without the nondegeneracy assumption (HX-2), with one fixed hypothesis (HX-6), and with the guarantee read ex ante (EM-8). No theorem on cost (HX-14). |
| Nested-model drafts | Less mature: three documents. The latest (`paper2.tex`) is taken as current, to be confirmed (S3-5; D16). | Finite, acyclic, undiscounted models in which a state–action pair carries a polytope of (successor distribution, expected reward) pairs, a-priori or final, or a stored sub-model; guarantee and ceiling from one backward induction, computed and never stored; tightening under refinement, given a consistency assumption; ambiguity per state–action pair. | Section 3.1 (row "World-model updating"); Sections 5.4, 5.8, 5.9, 5.11; decision 14; R2, R7; tasks 6.1, 6.4, 6.5. | The latest draft's definitions and its two propositions on evaluation and exactness as the statements for Stage 6 (C21). Not followed: its EMPO material and scripts (E20). Open: how nested models enter the hierarchy (HX-1). |
| Design document | Less mature. The plan was written from it and is newer (`lit-design-D17`). | The event game form, the per-rate kernels, the linear core with elimination, the instance table, the set-valued and free-energy recursions, the module table and the Lean sketch. | Sections 5 to 7 and Appendix A as a whole. | Where plan and document agree and a source disagrees, the source wins (GO-1, GO-2). Restored from the document where the plan dropped it: the chain of a model (CO-7), the geometric truncation bound (CO-12), the pitfalls (WP-11). |
| GameTheory (elazarg) | External Lean library by one author, on Lean and Mathlib `v4.36.0`, read at commit `8aab006e`; its public semantics still changed in November 2026 (S3-3). | A static game form and a sequential pair (`ExecutionProtocol`, `InformationModel`) into which game languages compile. Laws are Mathlib `PMF`s and utilities are real: no generic field, no ambiguity, no time or discounting. | Section 3.2; decision 8; L8; tasks 0.2, 0.4; cross-checks for tasks 3.1 and 4.4. | Not imported by the main library. Its conventions are followed where they fit (menus tied to information; two recall predicates). The connection is by bridge theorems in a separate library, for real scalars, rate 0, a start state and resolved ambiguity, with `FOSG.Game` as the target (DR-4; A2). |

The plan is itself one of the less mature materials. The register corrects it in 122 entries: 18 of
high, 70 of medium and 34 of low severity; 69 can be edited at once, 40 have a default to be
confirmed, and 13 need the user. No row of the sixteen reports was refuted as a whole.

## 2. Main findings: what was wrong or missing in the plan, and how it is resolved

The eighteen entries of high severity form seven findings. They are ordered by how much of the later
work depends on them. "Default" means: adopted unless the user objects.

**1. The model did not tie actions to information (CO-1; brief C1, C2).** In Appendix A the
available actions depend on the event type and the pre-event state, while a policy reads the
information state only. Nothing ensures that two pre-event states with the same information state
offer the same actions, so a policy is not well defined in general; and a policy cannot act
differently at two event types of one owner unless the information state determines the type. Both
existing libraries have the missing law: in the responsibility library the action shape is a
function of the label, in GameTheory the menu is a function of the information state. Without it
neither the tree view nor a bridge exists in general.
Default: availability is a function of the owner's information (stored there, or as a law on
reachable pre-event states); policies are supported on the available set and read the event type;
landing data at unavailable actions enter no metric.

**2. Goals and the count were not those of the sources (GO-1, GO-2, EM-2; brief C19, C20, C22).**
The plan deferred goals that are sets of states. The paper's goals are such sets, attained at the
first visit, so the embedding theorem of task 3.1 could not be stated. The user has decided that
reach goals and waypoint-sequence goals are both supported from the start (brief F9). A meaning is a
set of states or a set of finite history prefixes, each attained at the first hit, because a set of
complete histories does not fix the time of attainment. The count recursion of Section 5.5 matched
no source: it lacked the ζ-th powers and used symbols (X_h, q_h) that the note does not have. It is
replaced by the note's equation (2), V(s) = 1 + 1[s ∉ 𝒮^⊤] γ_h^ζ Σ_{s′} q(s′|s)^ζ V(s′). That
recursion presupposes a human who aims at the next target only; the paper's human model π_h(b, g) is
kept and the recursion is stated under this stepwise hypothesis. The paper's individual power (a
pointwise aggregate of capabilities, for any goal set) and the trajectory count (defined by a
kernel) stay two definitions, with an agreement theorem for the common case (EM-5).

**3. Not every metric is a linear backward induction, and a bracket is not what a coarse model
stores (ST-1, CO-3, ST-5; brief C28, C29).** (i) The recursion R_e of the steerability note is not
the steerability. It bounds S_r(s) from below and equals the greedy value under sufficient
conditions. The framework defines the capabilities C^g(s) with S_r(s), their greedy variants, and
R_e as a linear instance, linked by the note's Proposition 3; the worst-path product M(s) is a
second, non-linear instance. (ii) For a metric that takes a minimum or maximum over unresolved
choices, a pair of numbers per coarse step is valid for one vector of continuation values only. A
coarse step keeps the finer model or a set-valued annotation, and brackets are computed from it.
(iii) Ranges of the likelihood per option profile do not determine the degrees of responsibility:
two models with equal ranges have the values 1 and 1/2 of H&H's risk taken, on which two of the
measures are built. Responsibility is computed on the fine tree; on macro models only the
likelihood of the undesired outcome set is bracketed. For the core this means a generic recursion
on the rank over the stages of a move, of which the linear solver is one instance (CO-9).

**4. The responsibility view needs conditions that the plan did not state, and one claim is false
(ST-3, ST-4, WP-1, ST-2; brief C3, C4, C15, C26, C30).** The library's standing hypothesis is that
no information label occurs twice on a path. This is weaker than perfect recall, which the plan
named. It becomes a named predicate and a hypothesis of the view, not a part of the core's
well-formedness; recall is defined separately, in two strengths. The unfolding follows the library's
recorded conventions (successors of positive weight only; no node with a single successor), because
several measures change their value otherwise, and the plan's criterion "same path law, outcomes and
information structure" does not fix the degrees. Task 4.4 claimed that every metric is invariant
under reordering hidden sub-moves. For responsibility this is false: in the rock-throwing example
the library's `clbodm` (H&H's variant 0) gives 0 to one thrower and 1 to the other, depending only
on which hidden move is listed first. The task is restricted to the waypoint chain and the linear
metrics; for responsibility the order of sub-moves is data of the model. Prevention goals constrain
the robot's actions, not states, so histories record actions; under which reading equation (11) of
the steerability note is the probability of the goal is for the user (C11).

**5. Dependencies: the file format and the way of reuse (DR-1, DR-2; brief C18).** A file that uses
Lean's module system cannot import an ordinary file. The responsibility library consists of ordinary
files; all files of GameTheory are module files. The plan did not mention this choice.
Default: all framework files are ordinary files, recorded as a new representation choice, and
`Core/` does not import the responsibility library, so that it can be converted later. In a trial
build every module that the responsibility library's root file imports compiled unchanged under
`v4.36.0`, the toolchain of the framework and of GameTheory, so one version serves all three
(DR-3; one stand-alone example file has a defect that is older than the upgrade, E9). How the framework obtains that library is
the user's decision (A1). In every case single modules are imported, never its root file, and the
importing files form a library of their own.

**6. Three points at which a less mature material meets a mature one or a decided point, and the
user must decide (CO-2, S3-1, EM-1).** (i) Cyclic examples. The plan excludes cyclic models and the
rank is decided (brief F3), but the worked example of the trajectory-power note is stationary and
two propositions of the EMPO paper contain infinite sums. Default: such examples are stated with an
event cut and an error bound. A lemma outside the rank-based core could check stationary examples
exactly: on a finite state set a non-negative solution of V = c + KV with c > 0 is the only
solution (still to be proved). (ii) The scales: Section 4. Whatever is decided, the exact layer is
stated on count-level quantities with natural exponents. (iii) The harmful policy model. The paper's
sentence flips signs in logarithmic units; read literally, the intact robot counts a corrupted
future far below its true cost. The dynamic-consistency note computes a linear reading. Only the
user can say whether the sentence needs a correction; until then no hedge is formalised as the
paper's.

**7. Later stages: hierarchies and aspirations (HX-1, HX-2).** The plan's hierarchy (global levels,
total state maps, one option per coarse action) does not express the nested-model drafts (local
sub-models beneath single state–action pairs, sets of implementations, containment). The user
chooses how they enter; Section 5.9 is provisional, so nothing freezes before Stage 6. The
aspiration paper assumes that all reference simplices have full dimension. This cannot hold: the
feasible set of a state–action pair is a single point when all its successors are terminal. A Lean
theorem that copied the assumption would be vacuous, so the results are restated without it.

Findings of medium severity that change what the core stores are in Section 5; the others are in the
register.

## 3. Readings adopted where the materials disagree

One row per disagreement between a less mature material and another material. A question id in the
last column names the entry of `questions.md` that holds the default; the user is asked to confirm
those of classes B and C.

| Material | Disagreement | Reading adopted, with the reason | Ids |
|---|---|---|---|
| Trajectory-power note | The count recursion of the plan and the design document has no ζ-th powers | The note's equation (2). Reason: the note, the earlier long version of the paper and the dynamic-consistency note agree. | GO-2; D2 |
| | The count against the paper's I_h | Two definitions; agreement is proved for the goal set of all trajectories on a tree, stepwise policies and weight 1. Reason: the paper's I_h is defined for any goal set, and the recursion is not in its mature version. | EM-5 |
| | The note's aiming map against the paper's π_h(b, g) | π_h(b, g) stays the human model for goal labels; the count is defined by its kernel; the recursion holds under the stepwise hypothesis. Reason: the paper is mature. Whether the aiming map is model data or a derived object is open. *After the rulings: the aiming map is the believed behaviour for each aim, a field of the record, and the stepwise hypothesis is Assumption T (ruling 19).* | EM-2, GO-4; B5 |
| | Its worked example is stationary; the core has a rank | An event cut with an error bound; the numbers are not reproduced exactly. Reason: the rank is decided (brief F3). | CO-2; B3 |
| | Its example has one model per human; decision 1 has one joint model | One joint model; the example is the case in which the other agents have no private events. Reason: the note's own text and decision 1. | DR-7; B4 |
| | "Lumpable" in the plan against the note's conditions | Two notions: unresolvability (exact for cell averages) and strong lumpability (exact pointwise). Reason: these are the note's hypotheses. | CO-11 |
| | Model uncertainty: capabilities per hypothesis (this note) or after averaging (the "shared" case of the dynamic-consistency note) | Per hypothesis; the shared case is a second model in which the hypothesis is integrated out. Reason: no second metric is needed; the conflict is between two less mature notes. | ST-13; C18 |
| Steerability note and short paper | Note against short paper | The note. Reason: the short paper drops "layered" and shortens statements. | E15; RW-2 |
| | R_e as the steerability (plan) | R_e is a lower bound. Three objects are defined, and M(s) as a second instance (Section 2, finding 3). | ST-1; C12 |
| | Equation (11) against the probability of the goal event | Default: the note's simultaneous step, with (11) as a theorem under the hypothesis that the successor does not depend on the robot's current action. Reason: it is the note's game, and in its own example all readings agree. | ST-2; C11, E13 |
| | A fully rational overseer, or a given policy | Both: capabilities for a given goal-conditioned policy (linear per goal), and the optimal value under the hypothesis that the overseer observes the state. | ST-10, CO-10 |
| | Which fleet aggregate | F by default, F⁰ as a named variant. The axiomatic characterisation of F counts as unproved. | ST-8; C14, E14 |
| | Scales: S_r and F carry the prefactor 1/exponent, S_r⁺ follows the paper | The note's scales are kept until B1 is decided; exact examples use log-free quantities, which do not depend on it. | S3-1; C15 |
| Dynamic-consistency note | The hedge: the paper's sentence against the note's linear reading | The corrupted mode is defined on the log-free cost quantities, as the note computes it, and is not called the paper's until the user confirms. | EM-1; E4 |
| | Ties at β_r = ∞ (the paper gives no rule) | A parameter of the decision rule; default: uniform on the minimisers. Reason: it is the limit of the rule and reproduces the note. | EM-6; D10 |
| | "(G2) is required" (the note and the plan) | Deleted: (G2) is commented out in the paper's source. (G1) is an optional hypothesis. | S3-4; E7 |
| | "ρ = 1 suggested by the note" | Linearity is cited from the paper's equation (7); the note adds one reason; the time integral of decision 2 is the framework's own. | S3-7, RW-3 |
| | Binding later selves against "policy model" | Two parameters: the policy model under which power is evaluated, and the policy that generates the path law. Commitments are state components that restrict availability. | EM-7; D9 |
| | The average over the other humans' goals (the paper says only "averaged") | A probability measure per state, uniform in the flat case, separate from the weights of the sum in I_h. Reason: it reproduces the note. *Overtaken: no goal averaging; the two believed behaviours are given directly (rulings 3, 4 and 22).* | GO-3; C1 |
| Aspiration paper | The nondegeneracy assumption | Dropped; coefficient vectors replace tracing maps, "reference hull" replaces "simplex". Reason: the assumption cannot hold. | HX-2; E17 |
| | Three different hypotheses of the guarantee | One statement, recorded as the framework's: a convex aspiration set that meets the feasibility set at the start state. | HX-6; E18 |
| | The rule draws the action and the next memory state jointly | A decision rule is a policy plus a memory update. The guarantee is an existence statement and needs neither. | HX-5; C26 |
| | Where L ≥ ℓ holds | At the state where the aspiration is given (ex ante). A constraint along the trajectory is a separate requirement. | EM-8; C27 |
| Nested-model drafts | Three documents | The latest draft; the older main text supplies one counterexample. | S3-5; C21 |
| | "Coarse models store brackets" (design document, plan) | Brackets are computed, never stored (Section 2, finding 3). | CO-3 |
| | "Guarantee", "pessimistic" | Guarantee is the lower end, ceiling the upper end; the operations are named minimum and maximum over resolutions. Reason: in the mature source "guaranteed" is the minimum, which for harm is the best case. | GL-4; D15 |
| | Ambiguity per state (plan), per state–action pair (drafts), per history (library) | Rectangularity is defined by where ambiguity moves sit. In the core a resolution is a policy of the ambiguity agent; the tree view resolves per history, as the library does. | DR-5; B6 |
| | "Brackets only tighten" | With hypotheses: consistency, non-emptiness and, for stored summaries, accumulation. | WP-6; E20 |
| | The drafts' EMPO material and scripts | Not a source of any EMPO definition; numerical cross-checks only after alignment with the paper. | E20 |
| | Local sub-models against the plan's global levels | Until Stage 6: flat models with a refinement relation. The user chooses. *Overtaken: models of partial scope must be natively possible (rulings 11 and 13 to 16).* | HX-1; C22 |
| Design document | Errors shared with the plan: the count recursion; reach goals deferred | The sources win. | GO-1, GO-2; E21 |
| | Scalars of the linear core: semirings once, fields three times | The generic ordered field stays the standing setting; the linear core is stated for a commutative semiring where that is free. | DR-11 |
| Plan and reports, against the responsibility material | The plan's "product of the members' information maps" | Each member reads its own map; the class of states that a group cannot tell apart is a parameter of the view, by default the owner's information (H&H's model). | ST-7; C7 |
| | One report keeps single-action decision nodes; the library has no node with a single successor | The library's recorded conventions. Reason: the mature library wins. | ST-4; D7 |
| | Printed forms of the paper against the library | The library's values. | E11 |

## 4. The normalisation note in ten lines

1. Proposal ("probably"): factors 1/ζ on I_h, 1/ξ on P and 1/(ηρ) on L. The paper has none and is not changed; its Props 2, 4, 5 and 6 leave a constant λ free, and the proposal is "λ = 1/exponent".
2. Reading used: each level is built on the normalised level below, and T gets 1/η. The proposal does not name T; without the factor a trajectory without uncertainty gives L = T/η.
3. It is a reparametrisation: I° = I/ζ, P° = P[ξ/ζ]/ξ, T° = T[ξ/ζ, η/ξ]/η, L° = L[ξ/ζ, η/ξ, ρ]/(ηρ), with the paper's exponents in brackets. Orderings and policies are equal, every statement of the paper transfers, and no theorem is gained or lost.
4. Gain: one unit at all levels (one human: P° = I°; one state: T° = P°; no uncertainty: L° = T°; halving all capabilities lowers every level by one bit, which characterises this scale). Price: k goals attainable for sure give (1/ζ) ld k, not ld k.
5. Exact arithmetic rests on count-level quantities: X_h = Σ_g C^z, Y = Σ_h X_h^(−a), c = Y^b, W (the expected r-th power of the discounted sum of c) and a policy ∝ q^(−n). They stay in the field for all inputs when z, a, b, r, n are natural numbers, and among rational exponents only then. Paper's labels: a = ξ, b = η. Normalised labels: a = ξ/ζ, b = η/ξ (one human: only η/ζ). The same cases are exact on both scales; the recipe of plan:188–190 is right for the paper's scale only.
6. The robot policy is not covered. Equation (5) read literally with the new L is another policy wherever a robot action has random successors. Q_r normalised like L (b) and the unchanged policy (c) are the paper's policy and differ only in the label β_r (β_r = ηρ β₀ under (b)). Default: (b).
7. Other materials: count-level statements are untouched. Trajectory-power note: I_h = (1/ζ) ld V, and one stated case (ξ = 2 at ζ = 2) changes side unless the labels are translated. Steerability: S_r and F already have the prefactor 1/exponent, S_r⁺ has not. Aspiration threshold: 2^(−ηℓ) in place of 2^(−ℓ).
8. Translation of labels, recorded here because the notes are not rewritten (C3): dynamic-consistency note, (ζ, ξ, η) = (2, 1, 1) is the normalised η = 2, with β_r doubled under (b); trajectory-power note, ξ ∈ {1, 2, 4, 8} becomes {2, 4, 8, 16}; nested-model scripts, (2, 1, 1.1) becomes (2, 2, 2.2).
9. For the user: adoption; the factor on T; the policy option; the wording of Cor. 1 ("1 bit" as a binary choice, k ≤ 2^(ξ/ζ) − 1, or as one unit of I°, k ≤ 2^ξ − 1); the name of the unit; whether ξ and η keep their letters; whether S_r⁺ follows (B1, B2, C2, C15).
10. Recommendation: an exact layer over the generic field with natural exponents and no logarithms, and a layer over ℝ with one scale constant per level, of which the paper's scale and the normalised scale are two instances. Adopting or dropping the proposal later then costs no proof. Nothing was compiled; the formulas were rechecked numerically.

## 5. What changes for the core

The fixed points F1 to F13 stand. What changes is Appendix A, Sections 5.1 to 5.4 and the items of
Section 6.2. The constraints are cited by number and not repeated; the form of each change is
fixed by the core design of task 0.5 and tested in Stage 2.

| Item | Change | Brief constraints | Register |
|---|---|---|---|
| L1 distributions | One raw-weight carrier with the laws as predicates serves probability, sub-probability and count kernels; module-valued expectation; a computable support; bridges into Mathlib's simplex type and `PMF` | C11, C13, C14, C15 | DR-10 |
| L2 carriers | Universe `Type`; explicit enumerations and decidable equality, at least where the tree view needs them | C16, C17 | DR-8 |
| L3 actions, policies | Availability tied to the owner's information; policies read the event type; action types that need no casts in everyday statements | C1, C2, C6 | CO-1, DR-9 |
| Movers (new L-item) | A kind per mover; the ambiguity agent stays an ordinary mover; resolutions per information state in the core and per history in the tree view | C5, C7 | CO-4, DR-5 |
| L4 kernels, rank | An undiscounted pre-event kernel besides the per-rate data; the rank law on transitions of non-zero weight; terminal states and their continuation values. *After the rulings: no per-rate data; for each move the law of its waiting time (rulings 1, 7 and 20).* | C8, C9, C10 | CO-5, CO-6, EM-4 |
| L5 linear core | Stated for a commutative semiring with values in a module; order assumptions only for monotonicity | C12 | DR-11 |
| Recursion (new) | A generic recursion on the rank over the stages of a move; the linear solver, minima and maxima over a mover's actions and a set-valued operator are instances; contributions may depend on the whole move; histories record actions | C28, C29, C30, C31 | CO-9, CO-10, CO-14, ST-2 |
| L6 goals | The meaning map is a sum type (reach goal; waypoint sequence); weights, the goal-averaging measure and the aiming map sit above the core; the law "landing probability ≤ weight" is a named predicate. *After the rulings: volumes in place of goal weights; no goal-averaging measure; the aiming map is believed behaviour, a field of the record (rulings 3, 4 and 19; question B9).* | C19, C20, C21, C22 | GO-1, GO-3, GO-4, GO-5, EM-2 |
| Exact layer | Natural exponents on count-level quantities; logarithms and scale constants over ℝ only | C23 | S3-1 |
| L7 laws | Recall predicates and the start state are hypotheses of views, not clauses of well-formedness; the tree view follows the library's conventions | C3, C4, C26, C27 | ST-3, ST-4, CO-8 |
| Decision rules | Tie rules and memory updates are parameters of a rule, outside the core; operations are named by what they do (minimum, maximum) | C32, C33, C34 | EM-6, HX-5, GL-4 |
| File format (new L-item) | Ordinary files; `Core/` imports neither the responsibility library nor GameTheory | C18 | DR-1, DR-4, RU-6 |
| Words | Move, event, sub-move, landing kernel; `K` is the scalar field in Lean | C24, C25 | GL-1, GL-3 |

Not changed (brief F2 to F5, F7, F8): one mover per move, the rank as the certificate of
termination, behavioural policies as primitive, opaque states, observations as part of the state,
laws as separate predicates.

## 6. Questions of classes A and B, with their defaults

Class A is needed at Checkpoint 0, class B before the core is frozen at Checkpoint 2. Classes C
(29 questions, by stage), D (21, settled by a default) and E (21, possible errors or gaps in the
sources) are in `questions.md`. D3 to D6 are representation choices; they are the ones to move to
class A if the user wishes to decide them in person.

| Id | Title | Default |
|---|---|---|
| A1 | How does the framework obtain the responsibility library, and from when? | No file of the repository imports it until the user has chosen the carrier. Then a Lake dependency on a separate copy of its Lean sources, generated by script from a fixed commit; or a read-only copy inside the repository as a second Lake library. In every case module names and file contents are unchanged, and the importing files are ordinary files in a library of their own, outside the default build. |
| A2 | Decision 8: does "build on GameTheory wherever it fits" mean bridge theorems in a separate library? | Yes. GameTheory is required by the package and imported only by a bridge library outside the default build. A bridge holds for real scalars, rate 0, a fixed start state and resolved ambiguity. One trial bridge at the start of Stage 2; bridge theorems in Stages 3 and 4 are cross-checks, not checkpoint criteria. *After the rulings: "rate 0" reads "the weight 1 on every move", and "uncorrelated" is a condition of every bridge (rulings 1, 4 and 12).* |
| A3 | Version plan: one toolchain, and no change in the library's repository now? | Yes: Lean and Mathlib `v4.36.0` throughout, and no change in the library now. A later change is made on a new branch under the library's own rules, before the Lean release that removes the deprecated names it uses. To be tested once: that Lake builds the library's present commit under the framework's toolchain. |
| A4 | Passages in public files that the publication rule excludes | Remove them when the plan is corrected and add a rule to plan Section 8.6. The history is rewritten only on the user's instruction. |
| B1 | Normalisation of the EMPO scales: is it adopted, and in which reading? | Whatever the answer: the exact layer uses natural exponents on count-level quantities. Over ℝ: adopt, with each level built on the normalised level below and 1/η on T; ξ, η, ρ keep their letters. Until the user decides on the symbols, the paper's symbols keep the paper's meaning and the normalised quantities carry a mark. |
| B2 | Normalisation: which robot policy goes with the normalised L? | Q_r normalised like L: π_r ∝ (E 2^(−ηρ L(s′)))^(−β_r/(ηρ)). In the exact layer the exponent is a parameter, so this and the paper's unchanged policy are one definition. |
| B3 | Cyclic (stationary) examples: exact reproduction, or an event cut with an error bound? | Keep R11: an event cut with a bound for counts. Optionally, outside the rank-based core and for fixed policies, a uniqueness certificate. No cyclic models in the core. |
| B4 | One joint model, or one model per human? | One joint model with decision 1 as it stands; weights per human; the note's example is the case in which the other agents have no private events. |
| B5 | The human model for trajectory goals: an aiming map, or a policy for whole goals? | The count is defined by the kernel, with the aiming map as model data for trajectory goals; π_h(b, g) remains the model for goal labels in general; an agreement theorem covers the common case. (Register entry EM-2 words the default with the aiming map as a derived object; this difference is part of the question.) *After the rulings: settled by ruling 19, see B5 in `questions.md`.* |
| B6 | Is ambiguity resolved per state or per history? | In the core a resolution is the policy of the ambiguity agent on its information states; the tree view resolves per history, as the library does; decision 5 notes when the two agree. |
| B7 | Contact with GameTheory's maintainer | The user approves a text prepared by the project, before the dependency is added in Stage 2; the agenda is the interface list of the note on GameTheory. |
| B8 | Contributions to Mathlib or to GameTheory | Offer general, game-free lemmas to Mathlib in one batch of module files after Checkpoint 1; nothing to GameTheory unless its maintainer asks. |

## 7. Corrections to the workplan

"Reword": the task or checkpoint stays and its text changes. The register names the plan lines.
Changes to the rules of Section 8 are in the register (RU-1 to RU-8) and are not listed here.

**Stage 0**

- Reword 0.2: describe GameTheory from the pinned commit; the interface to propose is game-free mathematics as module files, and theorems about our models in our own bridge library (S3-3).
- Reword 0.3: complete the inventory; restore two pointers of the design document in 0.2 and 0.3 (WP-8).
- Reword 0.4 and L8: one toolchain serves the framework and both libraries; no adaptation of the responsibility library is needed for the build; test the dependency once (DR-3).
- Reword 0.5: two further L-items, the file format (DR-1) and the roles of movers (CO-4); each of L1 to L7 gets a condition that could refute it and the slice that tests it (DR-14).
- Add to 0.6: a semantic axiom audit; two source checks (no import of `Trial.`; every file reachable from the root file); `autoImplicit = false` on the library; a citation checker that works on the declaration dump (WP-3, RU-4).
- Add to 0.7: `LICENSE`, `NOTICE` when third-party code is copied, a short instruction file for new sessions (WP-9).
- Drop 0.1 and the plan's questions 1 and 2: they are answered (S3-8).
- Checkpoint 0: the version plan to approve is that of A3 (DR-3). All checkpoints: add a claims audit to the criteria (RU-4).

**Stage 1**

- Reword 1.2: availability tied to information; kinds of movers; an undiscounted pre-event kernel; the rank law on transitions of non-zero weight; "landing kernel" (CO-1, CO-4, CO-5, CO-6, GL-1).
- Reword 1.3: a resolution is a policy of the ambiguity agent on its information states (DR-5; B6).
- Reword 1.4: record which scalars the linear core needs (DR-11). Add: the generic recursion on the rank over the stages of a move, as brief C28 requires (CO-9).
- Add, next to 1.5: the truncation bound in its geometric form, and a bound for counts (CO-12).
- Reword 1.6: two lemmas, one for unresolvability and one for strong lumpability, and an acyclic counterexample (CO-11).
- Reword 1.8: name the route for exact examples over ℚ (`decide +kernel`) and confirm it with one test file (WP-10).
- Add: bridges of distributions into Mathlib's simplex type and `PMF`, as results outside the core (DR-4, DR-10).
- Checkpoint 1: the criterion "every statement over a generic ordered field" does not cover these bridges (DR-4).

**Stage 2**

- Reword 2.1: reach goals and waypoint-sequence goals; goal weights and the goal-averaging measure as two objects; the count by its kernel; the exact layer with natural exponents; general ρ only for natural ρ in the synchronous case, or deferred (GO-1, GO-3, GO-4, S3-1, EM-9).
- Split 2.2: (A) behaviour cells, p, q, S_r⁺, S_r, F and F⁰ on any finite model; (B) trajectory prevention goals, C^g and R_e for one robot (ST-8, ST-1).
- Reword 2.3: the unfolding takes a start state and the set of opened movers, assumes that no label occurs twice on a path, and follows the library's conventions (ST-3, ST-4, ST-6).
- Add three trial files: a bridge into GameTheory's `FOSG.Game` (DR-4); one coarse state–action pair delegated to a sub-model, with its guarantee and ceiling (ST-12); the aspiration rule with a memory update (HX-5).
- Add to 2.12: Tree 1 of the dynamic-consistency note as a fourth counterexample (WP-2). Reword 2.12(a) after Proposition 21 of the trajectory-power note, with the acyclic example of its Remark 22 (CO-17).
- "What to look for": the label condition and the recall predicates, in place of "perfect recall" (ST-3).

**Stage 3**

- Reword 3.1: the embedding under a product of per-human policies; it names both weight objects and the terminal continuation values; "occupation form = κ · per-event form"; profiles correspond at the level of the waypoint chain (EM-3, GO-3, EM-4, WP-1).
- Reword 3.2: the note's recursion under the stepwise hypothesis; the paper's I_h and the count as two definitions with an agreement theorem (GO-2, EM-2, EM-5).
- Reword 3.4: state the hypotheses of the weight theorem; drop "get the note from the user first" (EM-11, S3-8).
- Reword 3.6: two parameters (the policy model; the policy that generates the path law); decision rules with a tie rule; candidate theorem "no gain from binding"; the harmful policy model is not yet defined (EM-7, EM-6, EM-1).
- Reword 3.7: start with Cor. 1 and with Prop. 7 for a bounded k and the parameter b = e^(β_h); treat Props 8 and 10 as truncations (WP-2).
- Drop from 3.7, until the user has fixed their reading: Prop. 9 and Prop. 10 (WP-2; E1, E3).
- Reword 3.8: no theorem "the metrics satisfy their axioms" without a check of each axiom (WP-7).
- Add: bridges of path laws and values to GameTheory, as cross-checks with a time box (DR-4).

**Stage 4**

- Reword 4.1: correctness is equality of the likelihood and of the reach probabilities, for pure profiles of the opened movers and from a start state; the output satisfies `GTree.PosProb` and `GTree.NoUnary` (ST-4, ST-6, CO-8).
- Reword 4.2 and 4.3: the hypothesis is the label condition; 4.3 characterises no absent-mindedness, complete information and perfect group recall (ST-3).
- Reword 4.4: only the waypoint chain and the linear metrics, with GameTheory's theorem as a cross-check; for responsibility a statement per measure, group and information model (WP-1).
- Reword 4.5: C^g and S_r, the greedy variants, R_e as a bound, M(s); layering as a hypothesis; the hypothesis of the chosen reading of equation (11); F and F⁰ (ST-1, ST-2, ST-8, ST-9).
- Reword 4.6: the reduction to a hidden initial ambiguity move does not preserve every responsibility measure (ST-15).
- Reword 4.7: no "product information"; the library's `ownerInfo` by default (ST-7).
- Reword 4.8: the present answer is recorded in decision 3; the task remains only if the user wants measures with mixed scenarios (DR-12).
- Reword 2.3 and 4.2 once the user has chosen the measures to apply first (WP-5).
- Overview row 4 and Checkpoint 4: remove the claim that every metric is invariant under reordering (WP-1).

**Stages 5 to 9**

- Reword 5.2: the exact belief is relative to a full policy profile; independence of the own policy is proved under recall (ST-14). Reword 5.5: two priors, one partition, different posteriors (HX-13). Codes freeze at Stage 5, interpretation maps at Stage 8 (HX-4).
- Reword 6.1 after the user's choice on nested models (HX-1). Reword 6.2: say for which quantity aggregation is exact; exactness is per metric, through annotations (CO-11, HX-3).
- Reword 6.4 and overview row 6: brackets bound the likelihood of the undesired outcome set, not the degrees; the hypotheses are stated (ST-5, WP-6). Reword 6.5: locality for linear metrics under fixed policies only; add the drafts' example `ex:drop` as a counterexample (CO-3, WP-6). Reword 6.6: name the candidate theorems on merging members (CO-15).
- Reword 7.4: derive the intensity and Poisson forms from the bound of the finite layer (CO-12). Reword 7.6: first check what the pinned Mathlib offers (S3-12).
- Reword 9.2: Lemma 1 and three statements, without the nondegeneracy assumption; self-supporting families in `Core/Sets`; the recursion and the guarantee before the propagation rule (HX-2, HX-6). Reword 9.3 through the statements of 9.2 (HX-7).

**Module layout (Section 7.3)**

- Add a row `Bridges/GameTheory` (DR-4). Put the files that import the responsibility library into a library of their own (DR-2). Split `Agents/` into a finite and a measurable part (WP-4).

## 8. Checks made for this note, and what it leaves open

**Opened again** (read only): the EMPO paper's main text at the definition of goals, with (G1)
stated and (G2) commented out, and at equations (1) to (5); the trajectory-power note at its
equation (2); in the responsibility library `Tree.lean:226–240` (the label condition of
`GTree.wfB`, and `GTree.WF`), `Results/Convention.lean:27–33` (`GTree.NoUnary`) and
`Results/PContPos.lean:52` (`GTree.PosProb`); `plan.md`, Sections 3, 6, 7.2 to 7.4 and Appendix A.
They read as the reports say. Every other statement about a source rests on the reports and the
annexes.

**Open.**

1. The core design of task 0.5 was not available. Section 5 says what must change, not in which
   form.
2. Thirteen register entries need the user (S3-1, CO-2, EM-1, EM-10, ST-2, ST-16, ST-17, HX-1,
   DR-2, DR-7, DR-12, WP-5, RU-1), and forty defaults await confirmation.
3. Derivations of reporters or second readers, to be proved before the plan relies on them: the
   uniqueness certificate for cyclic systems; the truncation bound for counts; the order
   dependence of responsibility for groups; "no gain from binding"; the condition under which per-state
   and per-history resolution agree (register, Section 14; they need not agree even on a
   tree-shaped form, Stage 0 design check).
4. Not tested: that Lake builds the responsibility library at its present commit under the
   framework's toolchain; the route for exact examples over ℚ; whether `Fintype`-based
   enumerations block kernel evaluation.
5. Whether the copies of the trajectory-power note and of the nested-model drafts are the current
   versions (S3-8, S3-5).
6. Points on which the annexes differ. The default on the aiming map: derived object (EM-2) or
   model data (B5). The letters in text for the scalar field and for kernels: two proposals
   stand (GL-3; the names file, Section 6, item 1; D13 takes 𝕂 for the field and K for kernels);
   only the Lean side is fixed, where `K` is the field. Which moves of an embedded tree carry
   the waypoint flag: for the user in the register (ST-16), with a working default in C6. The
   exact examples named in C3 are those of the report `lit-dyncon` (Findings, 5.3), not of the
   note.
