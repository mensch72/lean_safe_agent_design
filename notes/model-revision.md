# Model revision at one blind spot: specification of plan task 2.15 (draft, 18 December 2026)

*Ported to `main` on 19 December 2026 from the other branch of `notes/branch-merge-2026-12-19.md`
(public commit `5f51507`). The port applies ruling 61 ("legal" becomes "IsPolicy": a
resolution *gives a policy at the draws*, `IsPolicyAtDraws`), ruling 65 (optima on information
states: the ends of the bracket are state-wise and are bounds for optima on information states)
and ruling 83 (which renames nothing that this note names); it shows questions C21 and D11 as they
stand on `main` (Section 5) and numbers the two readings of Section 5.2 as questions D25 and D26.
Passages added or changed by the port say "port"; elsewhere the note describes the branch on 18
December 2026.*

*19 December 2026: the paths of declarations moved by task 2.18 were updated; no statement changed.
`SafeAgents/Metrics/Goals.lean` was split into `SafeAgents/Models/Goals.lean` (`Meaning`,
`GoalSpec`, `GoalPolicy`, `AimPolicy`) and `SafeAgents/Power/Metrics.lean` (`hit`, `gac` and the
other first metrics, with their lemmas); where this document names the old file in describing what a
step did or read, it describes the state at that time.*

Written before the trial file of the task (plan rule 35). The frame is the plan's task 2.15 with its
neighbours 2.9 and 2.13 and their Done paragraphs (Section 7.4, Stage 2); Section 5.7, the item
"World-model updating (the AI player's view)", which keeps belief updating and model revision apart
(this task is model revision); Section 5.4 ("What a metric needs at a coarse step", "Non-linear
metrics"); Section 5.8 (macro view); Section 5.9; the glossary entry "Continuation value" (Section
4.2) and the blind spots it lists; L13 to L16, of which only L15 bears on the step (Section 7);
Stage 6 (tasks 6.1, 6.4, 6.5); `DECISIONS.md`, rulings 13 to 16, 18, 24, 30 and 31, and ruling 11
(`notes/what-belongs-where.md`, Section 1); questions C21, C22, C24 and D11 (`notes/questions.md`);
`notes/model-design.md`, Sections 7.1, 7.2, 7.4 and 9; `notes/two-level-models.md`, all of it; the
code `SafeAgents/Power/Inputs.lean`, `SafeAgents/Levels/Hierarchy.lean`, `Trial/Levels/Entity.lean`,
`SafeAgents/Core/Fin.lean`, `Core/Linear.lean`, `Core/Eval.lean`, `SafeAgents/Metrics/Goals.lean`
and `Trial/README.md`. This note is phase 1 of the step. It contains no Lean file. Phase 2 writes
the trial file after the main session has reviewed this note. Statements marked **[checked]** were
elaborated against the code in a private scratch file during phase 1: the proposed definitions, the
signatures of three statements, one statement with its proof (marked P*), and the numbers of the
example of Section 1.2, evaluated by the kernel.

**What the task tests.** One step of a coarse model is refined by a sub-model. (a) Are the numbers
that a metric needs at that step computed from the sub-model when they are needed, without being
stored? (b) Are the guarantee and the ceiling the minimum and the maximum over the choices that the
sub-model leaves unresolved, as functions of the continuation values? (c) Do the existing types
(the core, `SafeAgents/Power/Inputs.lean`, `SafeAgents/Levels/Hierarchy.lean`) carry this without a
change of the core? A change of the core is a finding, with the change it would need; none is made
here.

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. Which
numbers a candidate metric takes at a blind spot, and how it uses them, is part of each candidate
(ruling 30), so the step fixes no form of the inputs. For the forms that exist in the trial (the
replacement candidate (i) for linear metrics, its special case (ii), and the robust values with
minima and maxima) it states what the sub-model gives and which bounds hold, with counterexamples
where a bound fails. No rule for ambiguity is fixed (ruling 24): the minimum and the maximum are
the two ends of a bracket, not a choice between them.

**Words.** G is the coarse model, with states X. The *pair* is one step (x₀; e₀, y₀, a₀) of G: a
state, a draw and an action, as `StepInputs` indexes its steps. Gs is the *sub-model* beneath the
pair, with its own signature Ss, states Xs and type of laws. Its *entry law* is a law on Xs; its
*exits* are its terminal states; the *exit map* sends each exit to a state of G. The *unresolved
movers* are the movers of Gs whose choices the sub-model leaves open (a predicate `who`; by default
its ambiguity agent, ruling 18). A *resolution* is a state policy of the unresolved movers. The
*continuation values* v are the coarse values at the states of G below the pair; the *arrival
terms* are the coarse move's own terms at a landing state x′, cm(x₀; e₀, y₀, a₀, x′) +
κ(x₀; e₀, y₀, a₀, x′) · v(x′). Numbers at blind spots are inputs of a metric's formula (ruling
16), never data of a model.

Contents: 1. What the step delivers. 2. The construction. 3. Relation to existing declarations.
4. The tests. 5. Open points. 6. What is not in this step. 7. Scalars and cost. 8. Findings for
the note of Checkpoint 2.

---

## 1. What the step delivers

One trial file, `SafeAgents/Levels/Revision.lean`, the path the brief proposes. Reasons: it is a
two-level construction like `Hierarchy.lean` and `Trial/Levels/Entity.lean`; its general part (the
reader of a function of the continuation values, the values computed from a sub-model) belongs to
the inputs at blind spots of the row `Models/Macro` of plan Section 7.3, and the entry law and the
exit map to the links of `Models/Hierarchy`, which Stage 6 designs. It imports
`SafeAgents.Power.Inputs` only (which on the branch brought `SafeAgents.Core.Fin`,
`SafeAgents.Models.Goals` and `Trial.Models.Discount`; until task 2.18 `Metrics/Goals.lean`; on
`main` it imports `Trial.Models.Humans`, and with it `SafeAgents.Power.Axioms.Capability`; port). It
does not import `SafeAgents/Levels/Hierarchy.lean` (nothing of it is needed, Section 3) nor
`Trial/Levels/Entity.lean` (which imports `SafeAgents/Steer/Strategic.lean`, a file with `sorry`,
and so would keep the new file out of the audit). It changes neither the core, nor `Inputs.lean`,
nor another trial file.

General declarations are in the namespace `SafeAgents`, so that they can move to `Models/Macro`
unchanged; the example is in `SafeAgents.RevisionExample`. The names are proposals, fixed in phase
2 and entered in `NAMES.md` by the main session.

**When a test passes** (as in `notes/two-level-models.md`). A test passes if its statements can be
written and proved against the core and the trial files as they are. It fails if a statement
cannot be written, or cannot be proved, without such a change; a failure is a finding with the
change it would need. Phase 2 proves the statements marked P and evaluates the example by the
kernel; statements marked S may stay `sorry` (rule 37) and are attempted. As in task 2.9, a
statement left without proof is moved at the review to a file of its own that nothing imports
(here `Trial/Levels/RevisionOpen.lean`), so that `SafeAgents/Levels/Revision.lean` enters the audit.

### 1.1 Declarations of `SafeAgents/Levels/Revision.lean`

K is a semiring where nothing else is needed, a semiring with a linear order for the minimum and
the maximum, a commutative semiring for the superposition statement, and a linearly ordered
commutative ring for the statements with order (Section 7). V is a module over K; the guarantee and
the ceiling take V = K.

| Proposed name | Type, in words | Mark |
|---|---|---|
| `StepInput.read s f` | the affine map of an input: `s.const + s.kern.expect f`, for `f : X → V` | def |
| `StepInputs.only x₀ e₀ y₀ a₀ s bd` | the inputs with the one replaced step `s` at the pair and the boundary values `bd`; no input elsewhere | def **[checked]** |
| `arrivalAt cm κ x₀ e₀ y₀ a₀ v` | the arrival terms at the pair as a function on X: x′ ↦ cm(x₀; e₀, y₀, a₀, x′) + κ(…) • v x′; no weight, since the input replaces it | def **[checked]** |
| `EventGameForm.readValue G w σ cm κ bd x₀ e₀ y₀ a₀ F` | **the coarse value with the step at the pair read by `F : (X → V) → V`**, a function of the continuation values; every other step is read with the model's own landing law, contribution `w • cm` and factor `w * κ`; terminal states read `bd`; by `rankFix` | def **[checked]** |
| `EventGameForm.StepReadsBelow G x₀ F` | named hypothesis: `F v` depends on `v` only at states of rank below the rank of x₀ | def **[checked]** |
| `readValue_eq` | the defining equation of `readValue`, under `G.RankLaw`, `σ.OnMenu G` and `StepReadsBelow` | P |
| `readValue_below` | at states of rank below x₀ the value does not depend on `F` | P |
| `readValue_repl` | for an input `s` that charges only states below x₀: `linValueRepl` with `StepInputs.only … s bd` is `readValue` with `F v = s.read (arrivalAt … v)`; the replacement candidate is the affine case of the reader | P **[checked]** (signature) |
| `readValue_own` | with `F` the model's own step at the pair, `readValue` is `linValue` with the continuation `bd` | P |
| `readValue_mono` | if `F v ≤ F' v'` whenever `v ≤ v'` pointwise, then `readValue F ≤ readValue F'` at every state; for a well-formed G, a state policy that is a policy at the draws, and weights and factors κ that are not negative | P |
| `ExitsBelow G Gs exit x₀` | named hypothesis: every terminal state of Gs is sent to a state of rank below x₀ | def **[checked]** |
| `subValue Gs entry exit ws σs cms κs f` | **the value at the pair for one resolution**: the mean under the entry law of the staged linear value of Gs under σs, with contributions `ws • cms`, factors `ws * κs` and the continuation `f (exit s)` at its terminal states | def **[checked]** |
| `subInput Gs entry exit ws σs cms κs` | **the replacement input computed from the sub-model**: c* is the same mean with the continuation 0; K* is the image under `exit` of the mean under the entry law of the first-arrival law at the terminal states (`elimKernelL` of the weighted kernel `Gs.linKernel σs (ws * κs)` with the terminal states kept; an entry state that is terminal is its own exit), in canonical form (`FinDist.normal`) | def **[checked]** |
| `subInput_charges` | under `Gs.RankLaw`, `σs.OnMenu Gs` and `ExitsBelow`, K* charges only states below x₀; hence `InputsLower` for `StepInputs.only`, and `StepReadsBelow` for the readers below | P |
| `subValue_eq_input` | **superposition**: `subValue … f = (subInput …).read f` for every f (commutative scalars) | P **[checked]** (signature) |
| `subValue_mono` | `subValue` is monotone in f, for a well-formed Gs, σs a policy at its draws, and an entry law, weights and factors that are not negative | P |
| `subGuar`, `subCeil` | **guarantee and ceiling**: the same mean of the staged recursion in which the action stage of the movers `who` is the minimum (the maximum) over the menu (`Staged.withChoice who min`, `max`), the other movers following σs | def **[checked]** |
| `EventGameForm.Staged.withChoice_none` | `T.withChoice (fun _ => false) op = T` | P* |
| `subGuar_none`, `subCeil_none` | with no unresolved mover both are `subValue … σs …` | P |
| `subGuar_forced` | the same where every charged draw of a mover of `who` has a menu of one action, for every resolution that gives a policy at the draws | P (optional) |
| `subGuar_le`, `le_subCeil` | **the bracket at the step**: for every resolution ρ with `σs.updateGroup who ρ` a policy at the draws of Gs, `subGuar f ≤ subValue (σs.updateGroup who ρ) f ≤ subCeil f`, for every f; Gs well formed, entry law, weights and factors not negative | P **[checked]** (signature) |
| `subGuar_attained`, `subCeil_attained` | for every f some pure resolution ρ that gives a policy at the draws has `subValue (σs.updateGroup who ρ) f = subGuar f` (resp. `subCeil f`) | S |
| `refined_eq_repl` | the refined value for ρ, `readValue` with `F = subValue ρ ∘ arrivalAt`, is `linValueRepl` with `StepInputs.only … (subInput ρ)` (from `subValue_eq_input`, `readValue_repl`) | P |
| `readValue_bracket` | **the coarse value with the bracket inputs bounds the refined value**: `readValue` with `subGuar ∘ arrivalAt` ≤ the refined value for ρ ≤ `readValue` with `subCeil ∘ arrivalAt`, at every coarse state, for every ρ that gives a policy at the draws; κ ≥ 0 on coarse moves | P |
| `readValue_exact` | with no unresolved mover the two ends are equal, and equal to `linValueRepl` with `StepInputs.only … (subInput σs)` | P |
| `readValue_attained` | each end is the refined value of some resolution that gives a policy at the draws (from `readValue_below` and `subGuar_attained`) | S |
| `inputsGuar d l f`, `inputsCeil d l f` | the minimum (the maximum) of `s.read f` over a finite list `l` of inputs, `d` if `l` is empty: the finitely generated set of plan Section 5.4 | def **[checked]** (`inputsGuar`) |
| `inputsGuar_le`, `le_inputsCeil` | below (above) `s.read f` for every member `s` | P |
| `inputsGuar_eq` | if every member of `l` is the input of a resolution that gives a policy at the draws and one member attains the guarantee at f, then `inputsGuar d l f = subGuar f` (likewise the ceiling) | P |
| `StepInput.Below s s'` | named property: the constant and the kernel (as measures, pointwise) of `s` are at most those of `s'` | def |
| `read_mono_input` | `s.read f ≤ s'.read f` for `Below s s'`, a non-negative kernel of `s` and f ≥ 0: a pair of inputs as a range (`notes/model-design.md`, Section 7.2) | P |
| `OwnAmong` | named property: the coarse model's own step at the pair has the denotation of the input of some resolution that gives a policy at the draws (no constraint between the two models, ruling 15; Section 2.6) | def |
| `own_in_bracket` | under `OwnAmong`, the coarse value without inputs lies between the two ends | P |
| `likelihood_bracket` | the instance for the likelihood of a set of undesired terminal states under a fixed profile: cm = 0, κ = 1, the weight 1, `bd` the indicator of the set | P |
| `RevisionExample.*` | the example of Section 1.2 with its facts | def, kernel |

### 1.2 The worked example `RevisionExample` (over ℚ)

- *Coarse model* `coarse`: states s0, p, q. At s0 one draw, owned by a human (a player) with the
  single action go; the landing law is {p: 1/2, q: 1/2}, the waiting law `fixed 1`, a waypoint
  move. p and q are terminal; rank 1, 0, 0. The pair is (s0; go, s0, go).
- *Sub-model* `sub`, beneath the pair: states t0, ep, eq. At t0 one draw, owned by the ambiguity
  agent, with the menu [left, mix]: left lands at ep (waiting law `fixed 2`), mix at ep or eq with
  1/2 each (no wait); no waypoint flag. Entry law {t0: 1}; exit map ep ↦ p, eq ↦ q (t0 ↦ p, not
  read). The unresolved mover is the ambiguity agent; the resolutions `left` and `mix` are pure.
- *Metric*: the probability of reaching a target set g of coarse states, in the form of `gacRepl`
  (contribution `hit`, factor `1 − hit`, read with the coarse waypoint flag; boundary values 0);
  inside the sub-model nothing is collected (cms = 0, κs = 1). Two weights: 1 on every move, and
  δ = `WaitLaw.weightOf` of the piece weights 1/2 and 1/4 for the durations 1 and 2 (the factors of
  `BldgExample` in `Hierarchy.lean`, through a commutative semiring rather than `WaitLaw.discount`,
  which asks for a field; Section 7).

The facts, all **[checked]** by the kernel in phase 1 (with g's arrival terms at v = 0):

| Quantity | weight 1 | weight δ |
|---|---|---|
| K* of left; of mix (c* = 0 for both) | {p: 1}; {p: 1/2, q: 1/2} | {p: 1/4}; {p: 1/2, q: 1/2} |
| the coarse model's own step at the pair | {p: 1/2, q: 1/2} | {p: 1/4, q: 1/4} |
| g = {p}: left, mix; [guarantee, ceiling]; coarse value | 1, 1/2; [1/2, 1]; 1/2 | 1/4, 1/2; [1/4, 1/2]; 1/4 |
| g = {q}: left, mix; [guarantee, ceiling]; coarse value | 0, 1/2; [0, 1/2]; 1/2 | 0, 1/2; [0, 1/2]; 1/4 |
| g = {p, q}: [guarantee, ceiling]; coarse value | [1, 1]; 1 | [1/4, 1]; 1/2 |
| g = ∅: [guarantee, ceiling] | [0, 0] | |
| the pointwise lower input of left and mix, {p: 1/2}, for g = {p, q} | 1/2 (guarantee 1) | |
| likelihood of ending at q (cm = 0, κ = 1, `bd` its indicator) | [0, 1/2] | |
| who = none, the ambiguity resolved by mix, g = {p} | guarantee = ceiling = 1/2 | |

The coarse values with the bracket inputs (`readValue` at s0) equal the step values, since p and q
are terminal. What the facts show is listed with the tests (Section 4). Facts still to add in phase
2: `coarse_wf`, `sub_wf` (`wfB`, with `Enum` instances), the three-way order of `readValue_bracket`
at s0 for both resolutions, and `guar_not_input` (Section 4, T3), which follows from four of the
numbers above and the linearity of `FinDist.expect`.

---

## 2. The construction

### 2.1 A sub-model beneath one coarse step

The data of a delegation, all arguments (no new structure; Section 5.3):

- the coarse model G with the pair (x₀; e₀, y₀, a₀);
- the sub-model Gs, an event game form with its own signature, states and type of laws (ruling 48);
  ruling 15 puts no constraint between Gs and G;
- the *entry law* `entry : FinDist K Xs`: where Gs is entered when a₀ is taken at the pair. It
  belongs to the link and to neither model (ruling 24); in the `Link` type printed in
  `notes/model-design.md`, Section 9.1, it is `handUnder e₀ y₀ a₀`;
- the *exit map* `exit : Xs → X`, read only at the terminal states of Gs, like a continuation
  value: where the coarse model goes on when Gs ends there (`Link.handAt` with point masses; a
  model of partial scope stops at its exits, ruling 13). The hypothesis `ExitsBelow` asks every exit
  to be sent below x₀, so that the coarse recursion stays well founded;
- the *unresolved movers* `who : Ss.M → Bool`, and a state policy σs of Gs for the other movers
  (chance, believed behaviour, the modeller's own movers where they are resolved);
- the metric's quantities on Gs: the weight `ws` of its moves (from the metric's discount rule
  and the laws of Gs, `Gs.weight δ`; the rate rule is the same in all models of a modeller, ruling
  20 (ii), `notes/model-design.md`, Section 9.3), and what the metric collects inside, `cms` and
  `κs`, with the flags of Gs and its own counterpart of the target (the splice convention,
  `notes/model-design.md`, Section 7.2).

The pair is keyed by the source state as well as by the draw and the action, as `StepInputs`
keys its steps (`notes/model-design.md`, Section 7.2), although the core's landing kernel reads
only (e, y, a). On the branch the coarse model had to use the finite family of laws `WaitLaw K`,
since `Inputs.lean` was stated for it (finding 5); on `main`, `Inputs.lean` is stated for every
type of laws (ruling 85 (a)), and four statements of the trial file still take the default (port;
Section 8, finding 5).

### 2.2 The value at the pair for one resolution

Fix a resolution ρ, so that Gs is closed by σ = σs.updateGroup who ρ, and a function f on X, the
arrival terms at the exits' images. The sub-model's value from a state s of Gs is the staged
linear value under σ with contributions `ws • cms`, factors `ws * κs`, and at a terminal state s
the continuation f(exit s). Its mean under the entry law is `subValue … f`. The value at the pair,
as a function of the continuation values v, is `subValue … (arrivalAt cm κ x₀ e₀ y₀ a₀ v)`. This is
the splice convention of `notes/model-design.md`, Section 7.2, without building the spliced model:

- the play enters Gs at once by a move that is no waypoint move, so at an entry state the reader
  is the value below the target (B), not the capability (C); hence `gacMinOver` and `gacMaxOver`,
  which return 1 at a start state in the target, are not the readers, and their staged recursions
  are;
- the exit move carries the coarse draw's waypoint flag: the arrival terms at the exits are the
  coarse move's, read at exit(s);
- what Gs collects for the metric inside the step, with its own flags, is in the contributions of
  Gs;
- the weights of Gs replace the coarse move's weight (K* replaces both the coarse landing law and
  the weight of the step's duration).

### 2.3 Its replacement input (superposition)

For one resolution the value at the pair is affine in f: `subValue_eq_input` states
subValue … f = c* + Σ K*(x′) f(x′), with (c*, K*) = `subInput …`. The proof splits the linear
system of Gs by `linSolve_add` into the part with the continuation 0 (c*) and the part with the
continuation f ∘ exit; the second is, by `elimination_step` with the non-terminal states
eliminated, the expectation of f ∘ exit under the first-arrival law at the terminal states
(`elimKernel`, whose list copy `elimKernelL` agrees by `elimKernelL_toFinsupp`), since the
eliminated constant vanishes where the continuation is read only at terminal states. With
`readValue_repl`, the refined value for ρ is `linValueRepl` with the single input (c*, K*) at the
pair (`refined_eq_repl`): candidate (i) is exact for one resolution, for every vector of
continuation values. That route A agrees with the spliced model (route B) is **[checked]** by
scripts (`notes/model-design.md`, Section 9.2) and is not proved here (finding 7).

### 2.4 Guarantee and ceiling

`subGuar … f` and `subCeil … f` replace the action stage of the unresolved movers by the minimum
and the maximum over the menu, state by state (`Staged.withChoice`, the core's offer to a rule for
ambiguity, `notes/model-design.md`, Section 7.4). At the coarse level the ends are
`readValue … (fun v => subGuar … (arrivalAt … v))` and the same with `subCeil`.

- *Bracket.* For every resolution that gives a state policy that is a policy at the draws
  (`IsPolicyAtDraws`), the value lies between the two ends, at the step (`subGuar_le`, `le_subCeil`)
  and at every coarse state (`readValue_bracket`). The proof is `rankFix_rel` with the order: the
  minimum over a non-empty menu is at most every mean under a probability on the menu; the other
  stages are monotone for non-negative weights (`FinDist.expect` with non-negative entries).
- *Attained* (S). The ends are the values of pure resolutions that pick, at each draw, a first
  minimising (maximising) action of the menu (`subGuar_attained`, `readValue_attained`). So the
  ends are the minimum and the maximum over the resolutions, as plan Section 5.4 defines them.
- *State-wise (ruling 65; port).* The resolutions are state policies, and the ends are attained
  by state policies: they are the minimum and the maximum for an optimiser who observes the state
  (Section 9.4, item 1, makes this precise). The state policies include the lifts of policies on
  information states (`EventGameForm.liftInfo`), so the bracket holds for these too; for optima on
  information states the ends are bounds, the guarantee a lower bound for the minimum and the
  ceiling an upper bound for the maximum, as ruling 65 asks of a state-wise value (question D11;
  plan Section 5.4). No statement on information states is made in this step. For the ambiguity
  agent the core reads "resolutions that may depend on the state" (`Metrics/Goals.lean`; on `main`
  `SafeAgents/Power/Metrics.lean`).
- *Not stored.* Each end is a function of the continuation values that is not affine (concave for
  the guarantee, convex for the ceiling). No single input (c*, K*) reproduces it (Section 4, T3),
  so `StepInputs` cannot carry it; the reader takes it as a function (finding 1). The numbers of
  one vector, and the input of the resolution that attains them, are not a bracket for another
  vector, another goal or another rate (T4). This is the default of question C21 (plan Section 5.4)
  as Lean statements; on `main` the default stands (Section 5; port).

### 2.5 The coarse value with a step read by a function

`readValue` is the coarse recursion in which the step at the pair contributes F(v), with v the
values of the recursion itself, and every other step the model's own terms. It is defined by
`rankFix`, not as a `Staged` recursion: `Staged.Local` asks the landing stage to read only states
that the coarse landing law charges, and an input may charge others (the replacement candidate
allows it, `notes/model-design.md`, Section 7.2; finding 4). Its defining equation needs
`StepReadsBelow`, which `subInput_charges` gives for every reader of this step under `ExitsBelow`.
Since rank falls along every move, the pair is met at most once on a play, and the values below x₀
do not depend on F (`readValue_below`); a local refinement leaves the rest of the coarse model
below the pair unchanged, and changes the values above it (plan task 6.5).

### 2.6 The forms of inputs, and what the sub-model gives

| Form (ruling 30: candidates, not choices) | What the sub-model gives | Valid for | Statement |
|---|---|---|---|
| (i) the replacement (c*, K*) | `subInput` of one resolution | every vector, that resolution | `subValue_eq_input`, `refined_eq_repl` |
| (ii) the factor (a weight on the coarse landing law) | (i) divided by the coarse landing law, where K* charges only what that law charges | as (i), under the support condition | `factorStep` (exists); nothing new |
| a pair of inputs as a range (`notes/model-design.md`, Section 7.2) | a lower and an upper input that bound every resolution's input pointwise | every non-negative vector; not tight | `read_mono_input`; example: 1/2 against the guarantee 1 |
| the finitely generated set (plan Section 5.4) | the list of the inputs of the resolutions | every vector; min and max per vector | `inputsGuar_le`, `inputsGuar_eq` |
| the finer model itself (robust values) | the state-wise minimum and maximum over the unresolved choices | per vector, computed when needed | `subGuar_le`, `readValue_bracket` (S: attained) |
| (iii) a vector of moments (ρ ≠ 1) | not written in the trial | | not in this step |

What may be held next to the metric (ruling 16) is the sub-model or the list of inputs, both
valid for every vector of continuation values; what is computed when needed and not kept is the
pair of numbers of the guarantee and the ceiling. With no unresolved choice the forms coincide:
the bracket is exact and equals the replacement value (`readValue_exact`).

*The coarse step among the resolutions.* Ruling 15 lets the two descriptions disagree. Where the
coarse model's own step at the pair is the input of some resolution (`OwnAmong`; at the weight 1
in the example, mix), the coarse value lies in the bracket (`own_in_bracket`). This is neither of
the two cases that ruling 15 names: "consistent" would ask the sub-model's summary, here a set, to
be the coarse step, and "contained" asks the coarse description to be a set that contains the
summary. With no unresolved mover, `OwnAmong` is the consistent case. At the weight δ the example's
coarse step is the input of no resolution (a mixture of left and mix with weight λ on left gives q
the weight (1 − λ)/2 = 1/4 only for λ = 1/2, and then p the weight 3/8, not 1/4), yet its values
lie in the brackets: the property is sufficient, not necessary.

---

## 3. Relation to existing declarations

**Reused unchanged.** From the core: `EventGameForm` with `isTerminal`, `linKernel`, `weight`, `WF`
and `wfB`; `StatePolicy.updateGroup`, `OnMenu`, `IsPolicyAtDraws` (on the branch `LegalAtDraws`;
port); `Staged.linear`, `Staged.withChoice`, `Staged.value`, `Staged.linear_value`,
`Staged.linear_local`, `Staged.withChoice_local`; `linValue`, `linValue_eq`,
`linKernel_rankDecreasing`; `rankFix`, `rankFix_eq`, `rankFix_rel`, `rankFix_unique`, `RankLocal`;
`linSolve`, `linSolve_add`, `linSolve_unique`, `linSolve_mono`; `elimKernel`, `elimination_step`,
`elimKernel_support`; `elimKernelL`, `elimKernelL_toFinsupp`; `FinDist.normal`, `toFinsupp_normal`,
`expect_congr`, `expect_bind`, `expect_add_fun`; `WaitLaw.weightOf`. From
`SafeAgents/Power/Inputs.lean`: `StepInput`, `StepInputs`, `stepWith`, `ownStep`, `linValueRepl`,
`linValueRepl_eq`, `InputsLower`, `factorStep`, and `gacRepl` as the form of the example's metric.
From `Metrics/Goals.lean`: `hit`. All **[checked]** to exist with the signatures cited (by `#check`
or by use in the scratch file).

**Considered and not used.**

- `Hierarchy.lean`: `exitKernel`, `elimDur`, `condHold`, `macroForm`, `WaitSummary`. The exits of
  a sub-model are its terminal states, not the boundary of a cell, so the core's first-arrival
  kernel with the terminal states kept gives K*. No law of the waiting time of the coarse step is
  needed, because the replacement candidate takes K*, which carries the weights; a metric that is
  not linear in the weight would need the summary of durations of `Hierarchy.lean` (not in this
  step).
- `Entity.lean`: `value_le_of_noUnderstate`, `value_ge_of_noOverstate` bound a coarse maximum over
  lists of behaviours by a fine one, a different bracket (coarse against fine behaviours, not
  unresolved choices at one step); `addWith_bracket` is the bracket of the blind spot "a player
  that stands for several people". Importing `Entity.lean` would also keep the file out of the
  audit.
- `gacMinOver`, `gacMaxOver`: they read the capability at the start state, while the entry reads
  the value below the target (Section 2.2); their staged recursion `gacStaged` is `Staged.linear`
  with the hit terms, which the general definitions cover.
- `Link` (`notes/model-design.md`, Section 9.1): not in the code; designed at Stage 6. The entry
  law and the exit map are plain arguments here.
- `maxD`, `minD` (`SafeAgents/Steer/Strategic.lean`): a file with `sorry`; the minimum over a list
  of inputs is a fold of its own in `inputsGuar`.
- The set-valued recursion of `SafeAgents/Aspiration/SetValued.lean`: sets of value vectors under a
  policy, not sets of inputs over resolutions; not needed for brackets of scalars.

**New** (trial definitions, Section 1.1): the reader `readValue` with `StepReadsBelow`; the values
`subValue`, `subInput`, `subGuar`, `subCeil` with `ExitsBelow`; `StepInputs.only`, `arrivalAt`,
`StepInput.read`; the forms `inputsGuar`, `inputsCeil`, `StepInput.Below`; the named property
`OwnAmong`.

**What would need a change** (findings, none made here). Of the core: nothing for this step. The
splice as one event game form would need a sum of two signatures with an exit event, since the
waypoint flag reads the draw and not the landing (finding 7); it is not needed. Of
`SafeAgents/Power/Inputs.lean`: inputs per leg for sequence goals (finding 8), and the
generalisation to any type of laws (finding 5; on `main` made by ruling 85 (a), port); neither is
needed for this step.

---

## 4. The tests

| Test | What phase 2 shows | Passes if | A change is needed if |
|---|---|---|---|
| T1. The coarse value with the bracket inputs bounds the refined value | `readValue_bracket` (with `refined_eq_repl`: the middle term is `linValueRepl` with the sub-model's input); example: 1/2 ≤ 1, 1/2 ≤ 1 for g = {p} at the weight 1 | proved for every state resolution that gives a policy at the draws, every coarse state, with the named hypotheses only (WF, policies at the draws, non-negative weights and factors, `ExitsBelow`) | the reader cannot be stated without a field of the core (a weight or a flag that the core lacks) |
| T2. The bracket is exact when nothing is unresolved | `subGuar_none`, `readValue_exact` (and `subGuar_forced`); example: 1/2 = 1/2 with the ambiguity resolved by mix | proved | `withChoice` with no mover is not the linear recursion (it is: P*) |
| T3. The guarantee is no input of form (i) | `guar_not_input`: no `s : StepInput` has `s.read a = guarantee(a)` at the four arrival vectors 0, a{p}, a{q}, a{p,q} = a{p} + a{q}, since `read` is affine and 1/2 + 0 ≠ 1 + 0 | proved from four kernel values | — (a result, not a failure) |
| T4. The bracket for one vector of continuation values is not valid for another (default of question C21) | kernel facts: the bracket [1/2, 1] of g = {p} does not contain the value 0 of g = {q} under left; mix attains the guarantee 1/2 of {p}, and its input gives 1/2 for {q}, above that guarantee 0; at the weight δ the guarantee of {p} is attained by left (1/4), at the weight 1 by mix (1/2), so the input of one rate's minimiser is not the guarantee at another; the list of both inputs gives both guarantees (`inputsGuar`: 1/2 and 1/4) | the facts evaluate | — |
| T5. A pair of inputs as a range is valid and loose | `read_mono_input`; kernel: the pointwise lower input {p: 1/2} of left and mix gives 1/2 for g = {p, q}, where the guarantee is 1 | proved, and the fact evaluates | — |
| T6. For responsibility, the bracket bounds the likelihood | `likelihood_bracket`; kernel: the likelihood of ending at q lies in [0, 1/2] for every resolution | proved as an instance, without the responsibility library | — |
| T6′. Not the degrees (question C24) | not stated: a statement that the degrees are not determined by these brackets needs the degrees, that is the responsibility library, which this file does not import | — | — (left to task 6.4) |
| T7. The sub-model's values are computed when needed | `subValue_eq_input`, `refined_eq_repl`; the example evaluates the inputs by the fuel recursion (`elimKernelL`) and the canonical form | proved; kernel | `elimKernelL` or `linKernel` cannot express the weighted first arrival at the exits |

Responsibility in T6 is the likelihood of the undesired outcome set under a fixed profile and a
resolution, which is a linear metric (plan Section 5.4, "Non-linear metrics"); the guaranteed and
the minimax likelihoods γ and μ of question C24 are optima over the group's strategies, of the
second kind of plan Section 5.4, and belong to task 6.4.

---

## 5. Open points

**Questions C21 and D11 as they stand on `main` (port, 19 December 2026).** C21 (which
nested-model draft Stage 6 follows) keeps its default, the draft P2: the finer model is kept
beneath a coarse state–action pair and brackets are computed; after rulings 16, 30 and 31 a model
stores no numbers of a metric, and the numbers at a blind spot are inputs of a metric's formula,
held next to the metric. This step is that default in Lean (Sections 2.4 and 2.6). D11 is
answered by ruling 65: every result on optima is stated on information states, the case of an
optimiser who observes the state is the special case, and a state-wise value is a bound (a ceiling
for maxima). The step makes no statement on information states; its ends are state-wise, and for
optima on information states they are bounds (Section 2.4). On the branch both questions carried
a status line of 18 December 2026 from this step; on `main` they carry none, and the content of
those lines is in Sections 9.1 and 9.4.

### 5.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| Which choices are unresolved | an argument `who`; in the example the ambiguity agent of the sub-model; every statement holds for any set of movers, the modeller's own included | rulings 18, 24; `notes/model-design.md`, Section 7.4 |
| The rule for ambiguity | none fixed; the bracket is the pair of the state-wise minimum and maximum, the core's `withChoice` | ruling 24; `notes/model-design.md`, Section 7.4 |
| Resolutions | state policies of the unresolved movers; the bracket holds for all of them, and is attained by state policies (tight for an optimiser who observes the state; for optima on information states a bound, ruling 65; port) | question D11 (answered by ruling 65); plan Section 5.4 |
| Entry law | an argument, one law for the pair, from the link | ruling 24; `notes/model-design.md`, Section 9.1 |
| Exits and exit map | the terminal states of the sub-model; a total map to coarse states, read only at terminal states; spread exit laws not in this step | ruling 13; `notes/model-design.md`, Section 9.1 (`handAt`) |
| Flags at entry and exit | the entry move is no waypoint move (the entry reads B); the exit move carries the coarse draw's flag | splice convention, `notes/model-design.md`, Section 7.2 |
| What the metric collects inside | its own contributions and factors on the sub-model, with the sub-model's flags and counterpart of the target | `notes/model-design.md`, Section 7.2 |
| Weights inside the sub-model | the metric's weights of the sub-model's laws (`Gs.weight δ`), with the same rate rule as in the coarse model | rulings 20 (ii), 27, 38; `notes/model-design.md`, Section 9.3 |
| Keying of the pair | by (x, e, y, a), as `StepInputs` | `notes/model-design.md`, Section 7.2 |
| Exactness | per metric, through the inputs at the blind spot | rulings 16, 30; plan Sections 5.4, 5.9 |
| Where the numbers are held | the sub-model, or the list of inputs, next to the metric; the pair of numbers is computed when needed and not kept | ruling 16; question C21 (default); plan Section 5.4 |
| The responsibility quantity bracketed | the likelihood of the undesired outcome set under a fixed profile and resolution; not the degrees; γ and μ in task 6.4 | question C24 (default); plan Sections 5.4, 5.7 |
| "The coarse step among the resolutions" | a named property of this step (`OwnAmong`), neither "consistent" nor "contained" | ruling 15 |
| Value type of the bracket | scalars (V = K), which the minimum needs; the replacement statements for any module V | plan Section 5.4 |

### 5.2 Questions without a working default (rule 36)

None. Two defaults above are readings of this note rather than wording of the plan; they are
registered as questions D25 and D26 of class D (settled by the default unless the user objects).
Neither blocks the step, since the statements are written for every value of the argument.

- **R1 (question D25). The modeller's own choices inside the step.** Plan task 2.15 speaks of "the
  unresolved choices"; ruling 18 names ambiguity as what a model does not resolve. If the unresolved
  movers include the modeller's own movers (the implementations of a coarse action), the minimum is
  a worst case over its own later choices. The step takes `who` as an argument; which movers a given
  candidate metric brackets is part of that candidate (ruling 30).
- **R2 (question D26). Which likelihood.** Plan Section 5.4 brackets "the likelihood of the
  undesired outcome set per option profile"; task 6.4 names γ and μ. The step brackets the
  likelihood under a fixed profile and resolution (a linear metric), and leaves γ and μ to task 6.4.

### 5.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The folder `Trial/Levels/`, the namespaces `SafeAgents` and `SafeAgents.RevisionExample`.
2. No structure for a delegation: the sub-model, the entry law, the exit map, the unresolved movers
   and the metric's quantities on the sub-model are plain arguments (a record like `MacroSpec` of
   task 2.9 is the alternative).
3. `subValue`, `subInput`, `subGuar`, `subCeil` by the staged recursion (`Staged.value`, which the
   kernel evaluates), with `linValue` reached through `Staged.linear_value`; for large sub-models
   a table copy through `Staged.table_eq` is available and not written.
4. The exit map total and read at terminal states, not `Option`-valued.
5. The single replaced step as `StepInputs.only`, by decidable equality of the four components.
6. `readValue` takes the whole function of the continuation values, with the named hypothesis
   `StepReadsBelow`, rather than a function of the values at the exits' images only.
7. The minimum over a list of inputs as a fold with a default for the empty list.
8. The example's weight δ through `WaitLaw.weightOf` (commutative semiring), not
   `WaitLaw.discount` (field).
9. The example's metric in the form of `gacRepl` (value below the target), with boundary values 0.

---

## 6. What is not in this step

- Families of models of partial scope, links as a type, partial maps between models, consistency
  and containment of two independent models (Stage 6, task 6.1; rulings 11, 13 to 16, 24); the
  `Link` type of `notes/model-design.md`, Section 9.1.
- Nesting in general: more than one delegated pair, sub-models of sub-models, a sub-model beneath a
  coarse state (`handAt` with a spread law), two models side by side, the choice between coarse
  actions each with its own sub-model, ambiguity across models (`notes/model-design.md`, Section
  9.2, "Not examined"; requirement R7). Models of partial scope are designed anew at Stage 6 (plan
  Section 5.9; question C22, overtaken).
- The spliced model as an event game form (route B), and the proof that route A agrees with it
  (finding 7).
- Consistency under updates (task 6.5): the values above the pair change, the values below do not
  (`readValue_below`); what is said of inputs computed upstream is not in this step.
  *State (25 December 2026, trial):* done where a refinement is a reader of the step
  (`Trial/Levels/Update*.lean`). If the policy inside the sub-model is fixed, the sub-model's own
  input gives every coarse state the refined value (`optValue_subInput`); if a mover optimises
  there, no single input need be exact (`RevisionExample.guar_not_input`), and a bracket remains.
  States that do not reach the step keep their value (`optValue_unreached`). For optima taken state
  by state the old and the new bracket are nested, if the new inputs are at least as tight for all
  later values (`optValue_refine_bracket`). If a kept input is replaced, the lower bound can fall
  (`not_ReplaceNarrows`); if inputs that hold for all later values (`StepUpdate.Sound`) are
  accumulated, no refinement widens the bracket, and the refined value stays inside
  (`accumulate_bracket`).
- Responsibility: the degrees, γ and μ, perfect information (task 6.4; question C24).
  *State (25 December 2026, trial):* γ and μ of a set of terminal states, as optima taken state by
  state, are bracketed at every state and after every option (`coarse_gamma_mu_bracket`,
  `SafeAgents/Levels/Bracket*.lean`). Where every draw is made from one state they are optima over
  state policies (`isLeast_coarseGamma`, `isLeast_coarseMu`); for a mover who observes less, the
  minimum is a lower bound (`optValue_le_policy`). The ranges do not determine the difference of γ
  at two states (`not_RangesDetermineDifference`), and so not the degrees, which are built from such
  differences [by hand]. Section 10 now records the exact non-separating counterexamples, fixed-policy path-law identities, attainment conditions and a one-sided root `γ` bound. The reverse root inequality/equality, internal-node conditional-value identities and the information-policy minimax `μ` tree identity remain open.
- Sequence goals across the pair (finding 8); candidate (iii), the vector of moments for ρ ≠ 1;
  metrics that are not linear in the weight of a step.
- Belief updating (Stage 5; the other half of plan Section 5.7); EMPO metrics on models with
  ambiguity moves (question C23).
- Any change of the core, of `Inputs.lean` or of other trial files; the entries in
  `Trial/README.md`, `NAMES.md` and the audit, which the main session makes.

**Size of phase 2 (estimate).** About 35 general declarations and 450 to 600 lines, of which the
superposition statement (about 80 lines), the bracket at the step (about 60) and the coarse bracket
(about 50) are the longest; the example about 150 lines with about 15 kernel facts. One working
run of an agent. The risks are the proofs of `subValue_eq_input` (elimination with the
non-terminal states eliminated, and the list copy) and of the two S statements on attainment.

---

## 7. Scalars and cost

- **Over a semiring**: `StepInput.read`, `StepInputs.only`, `arrivalAt`, `readValue`,
  `StepReadsBelow`, `subValue`, `subInput` (with decidable equality of X and K for the canonical
  form), `readValue_eq`, `readValue_below`, `readValue_repl`, `subInput_charges`.
- **Over a semiring with a linear order**: `subGuar`, `subCeil`, `inputsGuar`, `inputsCeil`.
- **Over a commutative semiring**: `subValue_eq_input` and `refined_eq_repl` (through
  `Staged.linear_value`).
- **Over a linearly ordered commutative ring** (the generic ordered field included): the bracket
  statements, `readValue_mono`, `subValue_mono`, `read_mono_input`, the attainment statements,
  `own_in_bracket`, `likelihood_bracket`.
- **Over ℚ**: the example, by the kernel, with the definitions instantiated through the semiring
  and linear-order instances only (lesson of task 2.9: `[Field ℚ]` slows kernel checks).

**Cost, measured in phase 1** (scratch, under the lock, `LEAN_NUM_THREADS=2`): the imports of
`SafeAgents.Power.Inputs` alone take 5 s and 6.65 GB at their peak; the definitions with all the
example's facts of Section 1.2 take 6 s and 6.73 GB. The example adds about a second and under
0.1 GB; the import baseline is above the brief's 4 GB, as for every file that imports
`SafeAgents.Power.Inputs`. Lists stay short (K* has at most two entries), so the fuel recursion
suffices and no table is needed (L15: the table evaluator is for large models).

---

## 8. Findings for the note of Checkpoint 2

*Port (19 December 2026): Checkpoint 2 was passed on 14 December 2026 with the trial of task 2.15
put off (rulings 77 and 96). The findings stay as written.*

1. **The guarantee and the ceiling are not inputs of the replacement form.** At a step with
   unresolved choices they are piecewise affine functions of the continuation values, concave and
   convex, and in the example no single input (c*, K*) gives the guarantee at four vectors (1/2 + 0
   against 1). So `StepInputs` cannot carry them, and the step adds a reader of a function of the
   continuation values (`readValue`). No change of the core or of `Inputs.lean` is needed. This is
   the Lean form of the default of question C21.
2. **What can be kept and what cannot.** The list of the resolutions' inputs (the finitely
   generated set of plan Section 5.4) is valid for every vector of continuation values; the pair of
   numbers, and the input of the resolution that attains it, are valid for one vector and one rate
   only. In the example the minimiser for the same goal changes with the rate.
3. **A pair of inputs as a range is valid but loose.** `notes/model-design.md`, Section 7.2, says
   that an input known only as a range is a pair of inputs at which a monotone formula is
   evaluated. Such a pair bounds the value for every non-negative vector of continuation values
   when it bounds every resolution's input pointwise, but it is not the guarantee: 1/2 against 1
   in the example. The plan's guarantee and ceiling (Section 5.4) are tight and per vector; the
   two brackets differ.
4. `Staged.Local` asks the landing stage to read only the landing states that the coarse landing
   law charges. A step read by an input that charges others is therefore not a local staged
   recursion; `readValue` is written with `rankFix` and `RankLocal`, as `linValueRepl` is with
   `linSolve`. No change.
5. `SafeAgents/Power/Inputs.lean` is stated for the default type of laws `WaitLaw K`; ruling 48 asks
   for a fully general type of duration laws. The coarse model of a delegation must therefore use
   the finite family; the sub-model may use any type. Generalising `Inputs.lean` would lift this
   (a change of a trial file, not needed here). *Port: overtaken on `main`, where ruling 85 (a)
   made `Inputs.lean` generic in the type of laws. Four statements of the trial file
   (`inputsLower_only`, `readValue_repl`, `refined_eq_repl`, `readValue_exact`) still take the
   coarse model with the default `WaitLaw K`, since the port changes no statement; with a type `D`
   of laws in its place all four elaborate on `main` with the same proofs (a scratch copy).*
6. At the entry the reader is the value below the target, so `gacMinOver` and `gacMaxOver`, which
   return 1 at a start state in the target, are not the readers of a sub-model; their staged
   recursions are.
7. **The splice is not an event game form over one signature.** The splice convention gives an
   exit move the coarse draw's waypoint flag and the other moves of the same fine draw the fine
   flag, but the core's flag reads the draw (e, y), not the landing. A spliced model needs an extra
   exit event (a sum of the two signatures with an exit event type) or the hypothesis that no draw
   of the sub-model lands both at an exit and elsewhere. The step therefore represents the refined
   model through its inputs (route A); its agreement with route B is **[checked]** by scripts
   (`notes/model-design.md`, Section 9.2), not proved.
8. **Sequence goals.** `StepInputs` gives one input per step for all legs of a sequence goal
   (`seqCapRepl`). If the aimed behaviour inside the sub-model depends on the next target, the
   sub-model gives one input per leg, which `seqKernelRepl` cannot take without a change of
   `Inputs.lean` (an input per leg). Not in this step.
9. The core's well-formedness, the state policies and `withChoice` suffice for the bracket: it
   holds for every state resolution and is attained by pure state resolutions (attainment S), so
   it is tight only for an optimiser who observes the state, as plan Section 5.4 and question D11
   say; for optima on information states it is a bound (ruling 65; port). A confirmation, not a
   surprise.

---

## 9. Result (18 December 2026)

Phase 2 wrote `SafeAgents/Levels/Revision.lean` and `Trial/Levels/RevisionOpen.lean` (both
untracked). `SafeAgents/Levels/Revision.lean` imports `SafeAgents.Power.Inputs` only, has no `sorry`
and no axiom, and changes no other file. Sections 1 to 8 are left as reviewed; where phase 2 shows
them wrong, this section says so (Section 9.4).

### 9.1 The tests

| Test | Result | Declarations that show it |
|---|---|---|
| T1. The coarse value with the bracket inputs bounds the refined value | passed | `readValue_bracket` (every state resolution that gives a policy at the draws, every coarse state; hypotheses: both forms well formed, the coarse state policy a policy at the draws, weights and factors not negative, the entry law not negative; `ExitsBelow` is not needed for the bracket); `refined_eq_repl` (the middle term is `linValueRepl` with the sub-model's input); from `subGuar_le`, `le_subCeil`, `subValue_mono`, `readValue_mono`. Kernel: `RevisionExample.bracket_order` (both resolutions, both weights), `weight_one`, `weight_delta` |
| T2. The bracket is exact when nothing is unresolved | passed | `subGuar_none`, `subCeil_none`, `readValue_exact`, `subGuar_forced` (both ends), `EventGameForm.Staged.withChoice_none` (P*). Kernel: `exact_mix` |
| T3. The guarantee is no input of form (i) | passed | `RevisionExample.guar_not_input`, proved from four kernel values and the additivity of `FinDist.expect` |
| T4. The bracket for one vector is not valid for another | passed | Kernel: `one_vector_only` (all facts of Section 4, T4); `inputsGuar_eq`, `inputsCeil_eq` (the list of the resolutions' inputs gives the ends) |
| T5. A pair of inputs as a range is valid and loose | passed | `read_mono_input`; kernel: `range_loose` (1/2 against 1) |
| T6. For responsibility, the bracket bounds the likelihood | passed | `likelihood_bracket`; kernel: `likelihood` ([0, 1/2]). T6′ not stated, as planned |
| T7. The sub-model's values are computed when needed | passed | `subValue_eq_input`, `subInput_charges`, `refined_eq_repl`; kernel: `inputs` (the inputs by `elimKernelL` and `FinDist.normal`), `refined_left` (`linValueRepl` with the computed input of left is 1 for {p}, through `refined_eq_repl` and the kernel) |

The three statements marked S are proved, with one added hypothesis (Section 9.4, item 1):
`subGuar_attained`, `subCeil_attained` and `readValue_attained`. Their forms without it are false:
`RevisionExample.guar_not_attained`, with `two_not_oneSource`.

### 9.2 `sorry`

None. `Revision.lean` contains no `sorry`; `RevisionOpen.lean` contains no declaration, only a
module comment saying why (every statement of Section 1.1 is proved in `Revision.lean`). No task
is needed to remove a `sorry`.

### 9.3 Which declaration computes the example's metric

Sections 1.2 and 5.3 (item 9) say that the example's metric is "in the form of `gacRepl` (value
below the target)". That is wrong: in `Inputs.lean`, `gacRepl` is the capability C (1 on the
target, B elsewhere); the value below the target B is `linValueRepl` with the hit terms. The
example computes B, the reader at an entry state (Section 2.2):

- `RevisionExample.coarseAt r g F` is `coarse.readValue (wc r) σc (goal g) (kill g) 0 .s0 .go .s0
  .go F .s0`, where `goal g` is the indicator of `coarse.hit g` (read with the coarse waypoint
  flag), `kill g` is 1 minus it, the boundary values are 0, and `wc r` is the weight 1 or
  `coarse.weight δ`.
- The readers `F` of the pair are `lo r g` and `hi r g` (`subGuar`, `subCeil` of the arrival
  terms `arr g v = arrivalAt (goal g) (kill g) .s0 .go .s0 .go v`), `val r ρ g` (`subValue` under
  the resolution ρ) and `own r g` (`EventGameForm.ownRead`, the coarse model's own step). Inside
  the sub-model nothing is collected (`cms = 0`, `κs = 1`), with the weight `ws r`, 1 or
  `sub.weight δ`.
- By `refined_eq_repl` (instance `refined_left`), `readValue` with the reader `subValue ρ ∘
  arrivalAt` is `linValueRepl` with `cm = goal g`, `κ = kill g` and `StepInputs.only … (subInput
  …) (fun _ _ => 0)`: the B of the formula in `Inputs.lean`. At `s0`, which is in none of the
  goals, B and C agree, so every number of Section 1.2 is unchanged.

### 9.4 Findings that change Section 8 (and the sections they cite)

1. **The ends are attained only where every draw is made from one state.** This corrects Section 2.4
   ("Attained"), the S marks of Section 1.1, the row "Resolutions" of Section 5.1 and finding 9. The
   core's `withChoice` takes the minimum at each move (x; e, y), and what the action stage minimises
   (the contribution, the factor, the weight of the move) may depend on the source state x; a state
   policy reads (e, y) only. The ends are therefore the values of pure state resolutions under the
   named hypothesis `EventGameForm.OneSource` (no two states charge the same draw), which holds in
   every form whose draws keep their source as pre-event state. Without it they need not be: in
   `RevisionExample.two` two states draw the same (e, y), and what is collected depends on the
   source; the guarantee is 0 and every resolution that gives a policy at the draws has the value
   1/2 (`guar_not_attained`). The bracket itself holds for every state resolution (`subGuar_le`,
   `readValue_bracket`); it is tight for an optimiser who observes the source state of a move, not
   only its pre-event state. `gacMinOver` and `gacMaxOver` use the same construction. No change of
   the core is needed; the reading of "state" in question D11 and in the comment of `withChoice` may
   need this precision. *Port: on `main` question D11 is answered by ruling 65, and the docstring of
   `withChoice` says that it gives the values of an optimiser who observes the state, with
   information maps only a bound; the precision, the source state of the move, applies to both.*
2. **Fewer hypotheses than planned.** `subInput_charges` needs only `ExitsBelow` (no law of the
   sub-model); `readValue_below` needs no `StepReadsBelow`; `readValue_own` needs no law;
   `read_mono_input` needs no non-negative kernel. The statements with order need an ordered
   semiring (`Semiring`, `PartialOrder`, `IsOrderedRing`, and `LinearOrder` for the minimum), not a
   linearly ordered commutative ring (Section 7); commutativity is needed by `subValue_eq_input`
   and by what uses it (`refined_eq_repl`, `readValue_exact`, `inputsGuar_eq`, `inputsCeil_eq`,
   `own_in_bracket`).
3. **Changes to Section 1.1.** The attainment statements carry `OneSource` and a state policy of the
   other movers that is a policy at the draws; "pure" is stated where the menu is not empty (a point
   mass at an empty menu would charge an action off the menu).
   `EventGameForm.Staged.withChoice_none` comes before `subValue_mono`, whose proof uses it.
   `inputsGuar` and `inputsCeil` are folds of `min` and `max` over `StepInput.read`. Added public
   declarations: `readStep` and `readStep_local` (the one-step operator of `readValue`),
   `inputsLower_only`, `stepReadsBelow_read`, `ownRead` (the coarse model's own step at the pair),
   `stepReadsBelow_subValue`, `stepReadsBelow_subGuar`, `stepReadsBelow_subCeil` (the consequences
   of `subInput_charges` that Section 1.1 announces), `inputsCeil_eq` ("likewise the ceiling") and
   `OneSource`. Private auxiliaries: facts on weighted lists, folds of `min` and `max`, the
   first-arrival solution of a system read at its terminal states (`linSolve_terminal`), the
   comparison of two staged recursions with choice, and the construction of the attaining
   resolution.
4. **Findings 4 and 5 confirmed.** `readValue` is written with `rankFix`. `readValue_repl`,
   `refined_eq_repl` and `readValue_exact` need the coarse model with the finite family `WaitLaw K`
   (through `Inputs.lean`; on `main` no longer, finding 5, port); `readValue`, the bracket and the
   attainment statements hold for any type of laws, in both models.
5. **The estimate of Section 6 was low** (about 35 declarations and 600 lines planned). The
   general part has 50 public and 24 private declarations; the bracket and attainment proofs
   handle the action stage at the charged draws through five auxiliaries. The superposition
   statement, the expected risk, took about 50 lines, through `elimKernel_eq` on measures and
   `elimKernelL_toFinsupp`.

No free normative parameter is added: the rule for ambiguity stays open (ruling 24), and the
minimum and the maximum are the two ends of a bracket.

### 9.5 Cost

Measured under the lock with `LEAN_NUM_THREADS=2`:

- `lake env lean SafeAgents/Levels/Revision.lean`: 6.9 s, peak 7.55 GB (the general part alone: 4.9
  s, 7.47 GB; the imports alone: 6.65 GB, Section 7). The example, with the three checks of
  well-formedness, adds about 2 s and 0.1 GB.
- `lake build SafeAgents.Levels.Revision Trial.Levels.RevisionOpen`: passed without warnings, 15.6 s
  wall time (5.0 s and 3.1 s for the two modules), peak 7.73 GB; rerun after the last edit to the
  module docstring: 16.3 s (6.3 s and 3.6 s), peak 7.72 GB.
- *Port (19 December 2026), on `main`, with the docstrings of ruling 102:* `scripts/check.sh
  SafeAgents/Levels/Revision.lean` passed without a message in 43 s wall time; `lake build
  SafeAgents.Levels.Revision` passed in 19 s (the module 7.9 s).

### 9.6 Line counts

- `SafeAgents/Levels/Revision.lean`: 1589 lines; the general part 1235 lines (50 public and 24
  private declarations), the example `RevisionExample` 354 lines (three forms, 18 theorems, about 65
  facts evaluated by the kernel).
- `Trial/Levels/RevisionOpen.lean`: 17 lines, no declaration.
- *Port (19 December 2026):* on `main`, `SafeAgents/Levels/Revision.lean` has 3061 lines: the same
  statements and proofs, with `LegalAtDraws` renamed to `IsPolicyAtDraws` and every docstring in
  the form of ruling 102 (the constructors of the example's types included).

**Main session, at the review (18 December 2026).** `RevisionOpen.lean` held no declaration and
was not kept: since every statement of the step is proved, `Revision.lean` is the only file of the
step, and it is in the audit (`Audit/Sketch.lean`). The finding of Section 9.4, item 1, bears on
the core's `withChoice` (its action stage takes the move (x; e, y), source state included) and so
on `gacMinOver` and `gacMaxOver`: their ends are tight for an optimiser who observes the source
state of a move, and are attained by state policies under `OneSource`. It is recorded under
question D11 for the note of Checkpoint 2; no change of the core is made.

*Port (19 December 2026).* The paragraph above describes the review on the branch. On `main` the
file is not yet in the audit, and question D11 carries no record of the finding; the entries in
the audit, in `Trial/README.md`, in `NAMES.md` and in `notes/questions.md` (D25, D26) are made by
the main session with the port.

## 10. Information policies and responsibility trees (2 January 2027)

### 10.1 Non-separating information gives no universal comparison

**Question.** Must information-policy `γ/μ` agree with the state-wise values without `InfoSeparates`? **Answer:** no, and the two minimax orientations can fail in opposite directions. In the checked five-state `HiddenInfo` model, every legal information policy has root value `1/2`, while

    γ_state = 0 < 1/2 = min Γ_info,
    μ_state(nobody, player) = 1 > 1/2 = min M_info,
    μ_state(player, nobody) = 0 < 1/2 = min M_info.

Thus hiding maximisers can lower the cap and hiding minimisers can raise it. This does not refute the proved one-sided bounds. *Names:* `SafeAgents.HiddenInfo.infoGamma_gap_root`, `SafeAgents.HiddenInfo.infoMuCaps_gap_directions`.

### 10.2 A fixed information policy has the lifted core value

**Question.** What is a fixed information policy's value under the model's own reading? **Answer and formula:** for arbitrary weights, contributions, factors, boundary, group and information policy `τ`,

    infoValue G σ bd grp τ (G.ownRead w cm κ) =
      linValue G w (σ.updateGroup grp (G.liftInfo grp τ)) cm κ bd.

The underlying no-optimiser identity needs only `Semiring K` and `LinearOrder K`. For a terminal indicator, unit weights, zero contributions and unit factors, the value is exactly the path-law probability of reaching the indicator under the lifted policy, under the stated field, ordered-ring, waiting-law, well-formedness and policy-legality hypotheses. These fixed-policy identities do not identify information-policy optima with responsibility-tree optima or prove an internal-node conditional-value identity. *Names:* `SafeAgents.EventGameForm.optValue_fixed_eq_linValue`, `SafeAgents.EventGameForm.infoValue_eq_linValue`, `SafeAgents.EventGameForm.infoValue_terminal_eq_pathLaw`.

### 10.3 Attainment is exact; separation is sufficient

**Question.** When is the state-wise guaranteed likelihood the least information-policy value? **Answer and formula:** under the module's well-formedness, menu and step-reading hypotheses,

    IsLeast (G.infoGammaValues σ bad who R x) (G.coarseGamma σ bad who R x) ↔
      ∃ τ : InfoPolicy S K, (σ.updateGroup who (G.liftInfo who τ)).IsPolicyAtDraws G ∧
        G.infoValue σ (fun x => if bad x then 1 else 0) who τ R x =
          G.coarseGamma σ bad who R x.

An optimal state policy that reads the group's information supplies such a `τ`. For the minimax cap, under the additional `OneSource` and policy-legality hypotheses, an optimal minimising state policy reading its group's information prevents the cap from rising, and `AllReadInfo` for the maximisers prevents it from falling; the combined theorem gives equality under both conditions. `InfoSeparates` is a sufficient source of these reading conditions, not a necessary one, and Section 10.1 shows that no universal equality follows without them. *Names:* `SafeAgents.EventGameForm.isLeast_coarseGamma_infoValues_iff`, `SafeAgents.EventGameForm.isLeast_coarseMu_infoGroupMuCaps_of_readsInfo`, `SafeAgents.EventGameForm.isLeast_coarseMu_infoCaps_of_readsInfo_allReadInfo`.

### 10.4 The root tree-view result is one-sided

**Question.** How far does the fixed-policy path identity identify state-wise `γ` with responsibility-tree `γ`? **Answer and formula:** for a well-formed `G`, legal `π`, opened set `opened`, responsibility group `Gr`, pure opened-mover profile and label-based ambiguity resolution, the closed-profile core terminal value equals the corresponding tree likelihood. The state-wise guaranteed likelihood lower-bounds every such tree likelihood without `OneSource`, tree-shapedness or a recall hypothesis. If `G.TreeShaped x₀` and `G.AmbiguityObservesState` also hold, every tree resolution has a closed-profile core-value representative. Put

    O = Resp.closeProfileOpen S opened,
    γ_tree = Responsibility.gamma (treeOwner S (occLabels G opened x₀)) Gr
      (fun H => bad (endState x₀ H) = true) (treeView G opened π x₀) .here.

With `ownRead 1 0 1` abbreviating unit weights, zero contributions and unit factors, the root conclusion is

    G.coarseGamma (G.lift π) bad O (G.ownRead 1 0 1) x₀ ≤ γ_tree

The reverse inequality `γ_tree ≤ G.coarseGamma (G.lift π) bad O (G.ownRead 1 0 1) x₀` is not proved: it needs an optimal state policy representable by a pure label-based tree profile. Internal-node identities, the minimax `μ` tree identity, spliced-model consistency and partial-overlap design remain open. *Names:* `SafeAgents.Resp.linValue_terminal_eq_like_treeView_closeProfile`, `SafeAgents.Resp.coarseGamma_le_like_treeView_closeProfile`, `SafeAgents.Resp.exists_linValue_closeProfile_eq_like_treeView_of_treeShaped`, `SafeAgents.Resp.coarseGamma_le_gamma_treeView_root`.
