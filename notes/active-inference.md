# Active inference: specification of plan task 2.7 (draft, 18 December 2026)

*19 December 2026: the paths of declarations moved by task 2.18 were updated; no statement changed.
`SafeAgents/Metrics/Goals.lean` was split into `SafeAgents/Models/Goals.lean` (`Meaning`,
`GoalSpec`, `GoalPolicy`, `AimPolicy`) and `SafeAgents/Power/Metrics.lean` (`hit`, `gac` and the
other first metrics, with their lemmas); where this document names the old file in describing what a
step did or read, it describes the state at that time.*

Written before the trial file of the task (plan rule 35). The frame is the plan: task 2.7 of Stage
2 with the Done paragraphs of tasks 2.5 and 2.6; Section 5.11, test case 1 (expected free energy,
EFE); Section 5.4 (values as expected discounted sums; L5); the bridge "satisficing active
inference" (task 9.3); task 9.1; Section 7.3, row `ActiveInference`; decisions 4, 7 (with the
amendment on irrational constants in exact examples) and 12; L9, L11, L12 and L14 with their
results; Stage 5 (tasks 5.1 to 5.3). `DECISIONS.md`, rulings 16, 23, 24, 27 and 46; questions C19,
C34, D10 and D11; `NAMES.md` (EFE, "preference distribution", qualified "risk term" and "ambiguity
term"); `notes/mind.md`, all of it. The code read: `Trial/Mind/*.lean` (`withRecord`, `nextOwn`,
`fwdStep`, `fwdGo`, `fwdMass`, `bayesFilter`, `recordJoint`, `reachableBeliefs`),
`SafeAgents/Core/Fin.lean` (`Staged`, `linValue`), `SafeAgents/Core/Dist/FinDist.lean`
(`normal`). The literature as the plan cites it: Da Costa et al. 2020; Friston et al. 2021. This
note is phase 1. It contains no Lean file. Items marked **[checked]** were elaborated in a scratch
file outside the repository against the current code.

**What the task tests.** Can the EFE of a policy in an agent's own model (plan task 2.7) be
written on the existing types: the observations as r's labels (decision 12), the belief as the
filter of task 2.5, the predicted observations and the ambiguity derived from the form, the
sophisticated recursion on r's records, and the classical EFE of a policy; and where do these sit
relative to the linear metrics of Section 5.4?

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. The
EFE-minimising policy and the softmax of the EFE are candidate decision rules, and the classical
and sophisticated EFE are two candidate quantities: the note states what holds of each (linearity
for a fixed policy, the inequality between them, what needs ℝ), never that one is preferred.
Where a logarithm is needed, Section 4 lists what a generic ordered field allows and what needs
ℝ; no substitute for the logarithm is chosen.

Contents: 1. The step and its files. 2. Relation to existing declarations. 3. The tests.
4. Scalars and the logarithm. 5. Open points. 6. What is not in this step. 7. Findings for the
note of Checkpoint 2.

Notation. r is the agent whose EFE is computed, and G is the model it holds: an AI player's
model, or a human's own model (extension point A, the meaning of a code of task 2.6); the
declarations do not distinguish the two. σ is a full state policy; a *record* is r's list of
(label, action) pairs; β a belief, a measure on the pre-event states of r's move (the filter of
task 2.5). An *observation* is r's next label, or `none` if the play ends before r moves again: a
value of `Option S.Label`. p̃ is the preference distribution: positive weights on observations. lg
is a logarithm parameter of type K → K.

---

## 1. The step and its files

- `Trial/Mind/Inference.lean`: everything below marked def or P. It imports
  `Trial/Mind/Belief.lean`, and for `efeReal` and `efeSoftmax` the logarithm and the exponential
  of Mathlib (`Mathlib.Analysis.SpecialFunctions.Log.Basic`, which imports without a clash:
  **[checked]**). No `sorry`.
- `Trial/Mind/InferenceOpen.lean`: the statement marked S, which rests on the filter theorem of
  task 5.2. It imports `Trial/Mind/Open.lean`. Nothing imports it.

Alternative path, not taken: `Trial/ActiveInference/` after plan Section 7.3. The move is the main
session's. Namespace `SafeAgents.EventGameForm` for the constructions and a namespace `Mind.EFE`
for the example; names are proposals for `NAMES.md`. (Phase 2 put the example in
`SafeAgents.Mind.TwoDoors`.)

**When a test passes**: as in `notes/mind.md`, Section 1.

### 1.1 Declarations of `Trial/Mind/Inference.lean`

Marks: def; P (proved in phase 2); S (may stay `sorry`, in the open file).

*The observation model.*

| Proposed name | Type, in words | Mark | Plan |
|---|---|---|---|
| `endBefore G σ r x` | the probability that the play ends from `x` before r moves again: `Staged.linear` with reward 0, factor 0 at r's moves and 1 elsewhere, continuation 1 **[checked]** | def | Section 5.4 |
| `obsLaw G σ r x` | Ω(·∣x): the law of r's next observation from the state `x`, a `Meas K (Option S.Label)`: the image of `nextOwn σ r x` under r's label, plus `endBefore σ r x` on `none` **[checked]** | def | Section 5.11 (Ω "a conditional probability derived from the landing kernel"); decision 12 |
| `obsLaw_update` | Ω does not read r's own policy (from `nextOwn_update`) | P | C19 |
| `obsLaw_mass` | Ω is a probability, given `G.WF` and σ a probability on the menus | P | L9 |
| `predLand G e β a` | q(s′∣a): the law of the landing state after r takes `a` at its event `e` under the belief β: `Meas.bind β (land e · a)` **[checked]** | def | Section 5.11 |
| `predObs G σ r e β a` | q(o′∣a): `Meas.bind (predLand e β a) (obsLaw σ r)` **[checked]** | def | Section 5.11 |

*The belief update.*

| Proposed name | Type, in words | Mark | Plan |
|---|---|---|---|
| `fwdGo_append` | the forward pass of a record with one more entry is one forward step after the pass of the record (statement **[checked]**) | P | task 2.5 |
| `fwdMass_snoc` | the same for `fwdMass`, with the next label `l′` | P | task 2.5 |
| `update G σ r e β a l′` | the unnormalised update of β by the action `a` and the next label `l′` (the forward step applied to a belief) | def | glossary "Filter" |
| `update_mass` | the mass of `update … l′` is `predObs … (some l′)`: the normaliser is the predicted probability of the observation | P | Section 5.11 |
| `bayesFilter_snoc` | the filter of the extended record is the normalised update of the filter of the record, given that the mass of `fwdMass` of the record is not zero | P | Section 5.11; task 9.1 |

*The cost.*

| Proposed name | Type, in words | Mark | Plan |
|---|---|---|---|
| `riskWith lg p̃ q` | the risk term: `q.sum fun o w => w * (lg w - lg (p̃ o))`, which is KL[q‖p̃] for `lg = Real.log` **[checked]** | def | Section 5.11 |
| `entWith lg q` | the entropy `-(q.sum fun _ w => w * lg w)` **[checked]** | def | Section 5.11 |
| `efeCost G σ r lg p̃ β e a` | c(β, a) = `riskWith lg p̃ (predObs e β a)` plus the expected entropy of Ω at the landing states, `Meas.expect (predLand e β a) (entWith lg ∘ obsLaw σ r)` **[checked]** | def | Section 5.11 |
| `efeCostReal` | `efeCost` with `lg = Real.log` (noncomputable) **[checked]** | def | decision 7 |
| `riskList`, `entList`, `riskList_eq` | the computing forms on `FinDist`, which merge entries with `normal` before `lg` is applied; equal to the `Meas` forms (`toFinsupp_normal`; entries of weight 0 contribute 0 for every `lg`) | def; P | Section 4 below |

*The EFE.*

| Proposed name | Type, in words | Mark | Plan |
|---|---|---|---|
| `soph G σ r lg p̃ rule n rec l a` | the sophisticated EFE G(a∣q) with `n` steps to go, on r's records: the cost at the filter of `rec` at `l`, plus the expectation over `predObs` of the expectation, over the rule's action law at the extended record, of `soph` with `n − 1` steps (`none` contributes 0) **[checked]** | def | Section 5.11 |
| `sophFixed` | `soph` with the rule the action law of a fixed policy that reads r's record | def | Section 5.11 ("fixed policy") |
| `efeArgmin tie` | the rule that puts the weight of the tie rule on the actions of least `soph` | def | D10 |
| `efeSoftmax β` | the rule π(a) ∝ exp(−β · `soph` a), over ℝ (noncomputable) | def | Section 5.11 |
| `sophProfile n π rule` | a profile of `G.withRecord r`: at r's labels the rule reading the record, elsewhere π at the original state **[checked]** | def | L11 |
| `sophProfile_readsInfo` | `sophProfile` reads only the information of `withRecord` (it is a joint policy of the augmented model) | P | L11 |
| `landLaw σ r x₀ k` | the law of the landing state after r's k-th further action, with `none` once the play has ended: a `Meas K (Option X)` **[checked]** | def | Section 5.11 |
| `classical σ r lg p̃ x₀ T` | the classical EFE of the closed policy σ: the sum over k < T of the risk of the law of the k-th observation (`landLaw` bound with `obsLaw`) and the expected entropy of Ω under `landLaw`; with a fixed episode length it is the G(π) of the plan's bridge, without the step index as a state component | def | task 9.1; Section 5.11, bridge |
| example | Section 1.3 | P (kernel) | Section 5.11 |

### 1.2 Declarations of `Trial/Mind/InferenceOpen.lean`

| Proposed name | Type, in words | Mark | Rests on |
|---|---|---|---|
| `sophFixed_eq_linear` | for σ that agrees with a profile at r's moves and reads only r's record (a profile of `withRecord`), the expectation under the filter of the value of `Staged.linear` on `G.withRecord r`, with cost `efeCost` at the filter at r's moves and 0 elsewhere, equals the mean of `sophFixed` under σ's action law, at every record of positive mass | S | `bayesFilter_isPosterior` (task 5.2); a new statement, which phase 2 tries to prove from it |

The kernel-checked instance of `sophFixed_eq_linear` on the example goes into
`Inference.lean` (no `sorry`).

### 1.3 The worked example (over ℚ by the kernel, logarithm to base 2): two doors

- **Movers and moves.** Chance puts a reward behind door θ ∈ {0, 1}, 1/2 each. r either looks or
  rests. Then a chance move, after the landing of r's move, draws a bit: θ itself after looking,
  a fair coin after resting. r's next label shows the bit; r opens door 0 or 1. A last forced move
  of r collects, with label "found" or "not found"; then the play ends.
- **Preference distribution.** p̃ is 1/4 on each label showing a bit, 1/2 on "found", 1/32 on "not
  found", 1 on the end (`none`). All probabilities and weights are powers of 2, so every argument
  of lg is a power of 2 and the base-2 logarithm is exact (decision 7, amendment).
- **Costs.** At the start: looking has risk 1 and ambiguity 0, so cost 1; resting has risk 1 and
  ambiguity 1 (the coin is drawn after the landing state), so cost 2. After looking and seeing
  the bit, the door it names costs 1 and the other 5. After resting, either door costs 2.
  Collecting costs 0.
- **What the kernel evaluates.**
  1. The filter after each record (by `bayesFilter_apply`, through the semiring forms), and
     `bayesFilter_snoc` at each record as an instance.
  2. `soph` with `efeArgmin`: looking 1 + 1 = 2, resting 2 + 2 = 4; r looks and opens the door
     it is shown.
  3. `classical` of three closed policies: "look, open the door shown" 2; "rest, open door 0" 4;
     "look, open door 0" 3. `sophFixed` of "look, open door 0" is 1 + (1/2 · 1 + 1/2 · 5) = 4:
     the classical EFE is the smaller (Section 7, item 6).
  4. The instance of `sophFixed_eq_linear` at the start.
  5. With p̃ = 1/2 on "found" and 1/8 on "not found", certainty of "found" and a fair chance of
     either both have risk 1: KL prefers an outcome law near p̃, not the certainty of the
     preferred outcome (a feature of the risk term, not a finding about the framework).
- **The logarithm in the kernel.** The kernel cannot evaluate `Real.log`. The example evaluates
  `riskList` and `entList` with `lg` a table of base-2 exponents on the powers of 2 that occur,
  over ℚ; `efeCostReal` at `Real.logb 2` follows by the cast from ℚ to ℝ (a ring map) and
  `Real.logb` on powers of 2, a short transfer lemma. If the transfer costs more than a few
  lemmas, the example stays at the table and the gap is reported (Section 5.4, item 4).

All numbers above were computed by hand for this note; phase 2 confirms them by the kernel.

---

## 2. Relation to existing declarations

**Reused unchanged.** `withRecord`, `Record`, `nextOwn`, `nextOwn_update`, `fwdStep`, `fwdGo`,
`fwdMass`, `bayesFilter`, `bayesFilter_apply`, `bayesFilter_update`, `recordJoint`,
`reachableBeliefs` (`Trial/Mind/Belief.lean`); `Staged.linear`, `Staged.linear_local`,
`Staged.linear_value`, `StatePolicy.ReadsInfo`, `Profile` (`Core/Fin.lean`); `FinDist.normal`,
`toFinsupp_normal`; `bayesFilter_isPosterior` (`Trial/Mind/Open.lean`, in the open file only).

**New.** The observation model (`endBefore`, `obsLaw`, `predLand`, `predObs`); the update
(`fwdGo_append`, `fwdMass_snoc`, `update`, `update_mass`, `bayesFilter_snoc`); the cost
(`riskWith`, `entWith`, `efeCost`, list forms); the EFE (`soph`, `sophFixed`, the two rules,
`sophProfile`, `landLaw`, `classical`); the example.

**Considered and not used.** `reachableBeliefs` enumerates the beliefs; `soph` recurses on
records, whose filters are the reachable beliefs, because a rule needs the record to extend it.
A recursion on the beliefs themselves would need equality of beliefs as a key (decidable over ℚ,
not over a generic field). `Staged` with a procedure (`withChoice`): see Section 7, item 2.

**Would need a change: none found.** The scratch check compiled `endBefore`, `obsLaw`,
`predLand`, `predObs`, `riskWith`, `entWith`, `efeCost`, `efeCostReal`, `soph`, `sophProfile`,
`landLaw` and the statement of `fwdGo_append` against the current core and trial files.

---

## 3. The tests

| Test | What phase 2 shows if it passes | What would show that a change is needed | Bears on |
|---|---|---|---|
| T1. Observations from the form | `obsLaw`, `predObs` from the information map and the landing kernel; `obsLaw_update`, `obsLaw_mass` | an observation model that needs a component the form does not have | decision 12 |
| T2. The belief update | `bayesFilter_snoc`, `update_mass` without recall | an update that needs a filter other than that of task 2.5 | decision 4; C19 |
| T3. The risk term and the ambiguity term | `efeCost` generic in `lg`; `riskList_eq`; the example's costs | a cost that cannot be written over the measures of the core | Section 5.11 |
| T4. The sophisticated recursion | `soph` with `efeArgmin` on the example: look, then the door shown | a recursion that needs beliefs as keys | Section 5.11 |
| T5. A fixed policy gives a linear metric | `sophFixed_eq_linear` stated, its instance by the kernel | a fixed-policy EFE that is no instance of `Staged.linear` on the augmented model | Section 5.11; L12 |
| T6. The rule is a policy of the augmented model | `sophProfile_readsInfo` | a rule that cannot be a profile entry of `withRecord` | L11 |
| T7. Classical and sophisticated | the example's 3 against 4 | none expected | task 9.1 |
| T8. The logarithm | the table over ℚ and the transfer to `Real.logb 2` | a transfer that does not go through the cast | decision 7 |
| T9. No case splits | as in `notes/mind.md` | more than a few such statements | L3 |

The plan's test case 1 of Section 5.11 is T3 to T5 together. L14 bears on `landLaw`: it is the
list path law of `pathLawFrom` stopped at r's moves; phase 2 states the agreement if it is short.

---

## 4. Scalars and the logarithm

| Declaration | Scalars |
|---|---|
| `endBefore`, `obsLaw`, `predLand`, `predObs`, `update`, `update_mass`, `fwdGo_append`, `fwdMass_snoc`, `landLaw` | a semiring |
| `bayesFilter_snoc`, `soph`, `sophFixed` | a field (the filter divides) |
| `riskWith`, `entWith`, `efeCost`, `classical` | a commutative ring with a parameter `lg : K → K` |
| `efeArgmin` | the generic linearly ordered field (it compares) |
| `efeCostReal`, `efeSoftmax` | ℝ (`Real.log`, `Real.exp`) |
| example | ℚ by the kernel, with a table for `lg`; ℝ by transfer |

**What a generic ordered field allows.** Everything but the logarithm and the exponential: the
filter, the predicted laws, the update, the recursion of `soph` for any `lg`, the argmin rule,
and the linearity of the fixed-policy EFE in the cost. A generic ordered field has no logarithm.
**What needs ℝ.** The risk term as a KL divergence and the ambiguity term as a Shannon entropy
(plan Section 5.11), the softmax rule, and every statement that uses a property of the logarithm
(the decomposition of task 9.1, the inequality of Section 7, item 6, which is the log-sum
inequality).

**Options for the logarithm** (listed, not chosen; the working default of Section 5.1 is the
plan's):

- (a) ℝ with `Real.log`, as plan Section 5.11 and decision 7 say. Mathlib's `Real.log 0 = 0` makes
  w · log w = 0 at w = 0, as wanted, but also makes KL finite where p̃ is 0 on an observation of
  positive probability, where it should be +∞ (Section 5.2, question I2).
- (b) Definitions generic in a parameter `lg : K → K`, with the Shannon quantities at
  `lg = Real.log` and the kernel examples at a table. This is a structural layer: properties of
  `lg` enter as hypotheses where they are used.
- (c) Generic functionals in place of KL and entropy, which include divergences and entropies of
  order 2 (χ², Gini–Simpson) that exist over any ordered field. These are other quantities, not
  the EFE of the literature; they are listed as candidates and not written in this step.
- (d) Exact examples whose probabilities and weights are powers of 2, so that log₂ is rational
  there (decision 7, amendment WP-2: irrational constants as parameters).

---

## 5. Open points

### 5.1 Open points with a working default

| Point | Working default | Source |
|---|---|---|
| What an observation is | r's next label, or `none` if the play ends first | decision 12 |
| The hidden state of the ambiguity term | the landing state of r's move; Ω(·∣x′) is the law of r's next observation from x′ | Section 5.11 (Ω "derived from the landing kernel"); Section 7, item 1 |
| The belief | the filter of task 2.5, relative to a full state policy; it does not read r's own policy | decision 4, amendment; C19 |
| The logarithm | (a) for the EFE proper, written as (b) with `lg = Real.log`; (d) for exact examples | Section 5.11; decision 7 |
| The preference distribution | positive weights on `Option S.Label`, the same at every step, not normalised (normalising each step shifts the risk by a constant per step) | Section 5.11 |
| The horizon | the number `n` of r's further moves; with `n` at least the rank of the start state, `soph` covers every play | Section 5.11 |
| Ties of the argmin rule | a parameter; the example takes the first | D10 |
| Discounting of the EFE | none (Section 5.11 sums undiscounted); a weight per move as in `linValue` is a choice to revisit | ruling 27 |
| Probability zero | statements in product form; `bayesFilter_snoc` with the hypothesis of non-zero mass | C34 (no default; the form does not depend on it) |

### 5.2 Questions without a working default (rule 36)

None blocks the step.

- **I1. What is the cost of the end of the play?** The observation `none` has a weight in p̃ and
  enters the risk term like any label. Options: (a) as written (the example puts weight 1 on it,
  so a certain end costs 0); (b) no term once the play may end (the sum stops), which differs
  from (a) when the end is uncertain; (c) the end as a state of the form with its own label
  (a change of the model, not of the code). *Proposal:* (a), since it needs nothing new.
- **I2. Preferences of weight 0.** With (a) of Section 4, KL against a p̃ that is 0 on an
  observation of positive probability is finite by Mathlib's convention. Options: (a) a named
  hypothesis that p̃ is positive on every observation that can occur (the scratch definitions
  assume it nowhere; statements carry it); (b) values in `EReal` or `WithTop`, so that the cost
  is +∞; (c) a large finite penalty, a normative parameter. *Proposal:* (a).

### 5.3 Normative parameters left free (for `notes/normative-parameters.md`)

- **The preference distribution p̃**: the AI player's goal when the EFE is its decision rule
  (normative, of the kind of C1); descriptive when the EFE is believed behaviour of a human
  (K4).
- **The precision β of the softmax rule**: N8-like for the AI player, K4 for a human. A change of
  the base of the logarithm multiplies every EFE by a constant, so with the softmax the base and
  β are one parameter; with the argmin the base does not matter.
- **The decision rule** (argmin of the sophisticated EFE, its softmax, or the classical EFE of a
  policy): an entry under C8. **The tie rule**: D10. **The horizon** n.
- **What counts as an observation and as the hidden state**: a modelling choice of the analyst
  (Section 7, item 1), descriptive.

### 5.4 Choices to revisit

1. Observations of type `Option S.Label` (labels and the end). Alternative: a separate observation
   component of the state read by the information map; decision 12 makes the two the same.
2. `soph` recurses on records with fuel `n`, not on the graph of reachable beliefs.
3. One cost per decision of r. Alternative: a cost per move (the risk of every move's label),
   which would make the EFE an instance of `linValue` for every move.
4. The ℝ form of the example by transfer from the ℚ table; if the transfer is long, the example
   stays at the table.
5. `classical` for closed policies (the open-loop sequences of the literature are the policies
   that read only r's own past actions); the open-loop form is not written separately.

---

## 6. What is not in this step

- **Task 9.1.** The decomposition of the EFE per step as −E ln p̃ − I(S;O) (the caution of
  Section 5.11), with S the hidden state of Section 5.1; the convexity of the classical EFE
  in expected totals; the inequality "classical ≤ sophisticated" for a fixed policy in general
  (the example shows one instance); active inference as a human model in an analyst's model (the
  extension point: `sophProfile` with `efeSoftmax` as believed behaviour `cond h g` of
  `Trial/Models/Humans.lean`, with a preference distribution p̃_g for each goal, the plan's first
  role; Section 7, item 7).
- **Task 9.3.** Satisficing active inference (the bridge to aspiration rules).
- **Stage 5.** The filter theorem (task 5.2), on which `sophFixed_eq_linear` rests; the
  partially observed decision problem and the recursion on beliefs (task 5.3), for which `soph`
  is a candidate form with the cost generalised to the reward between r's moves
  (`notes/assistance.md`, Section 6); the memory augmentation in general (task 5.1).
- Continuous states and observations; learning of the model's parameters; variational
  approximations of the belief (the filter here is exact).
- Any change of the core or of another trial file. Entries in `Trial/README.md`, `NAMES.md` and
  the audit are the main session's.

**Size of phase 2 (estimate).** `Inference.lean`: about 40 to 50 declarations and 700 to 1000
lines; the update lemmas (`fwdGo_append`, `bayesFilter_snoc`) and `obsLaw_mass` are the longest
proofs, the example's model the longest data. `InferenceOpen.lean`: one statement, under 60 lines
with its proof attempt. One to two working runs of an agent. Risks: the transfer of the example
to ℝ (Section 5.4, item 4), and kernel time of `soph` if records are not normalised (`normal`
where lists grow).

---

## 7. Findings for the note of Checkpoint 2

1. **With the pre-event state as hidden state, the ambiguity term vanishes.** Observations are
   functions of states (decision 12): r's next label is the label of r's next pre-event state.
   If the hidden state s′ of the EFE is that state, Ω(·∣s′) is a point mass and the entropy is 0
   for every model. The term is non-zero only for chance between the landing state of r's move
   and r's next label, which is why the working default takes the landing state (Section 5.11
   derives Ω from the landing kernel). The example's ambiguity of resting comes from a chance move
   after the landing.
2. **The rule-driven recursion does not reuse `Staged`.** Section 5.11 puts the recursion on the
   graph of reachable beliefs and calls the case π ∝ exp(−βG) "a backward induction, as for the
   power-law policy". The power-law policy is a staged recursion on states, whose act stage sees
   the action values at one state. An EFE rule needs action values at a belief, which mix
   states, so it cannot be an act stage of `Staged` on the model or on `withRecord`; it needs
   its own recursion on records (`soph`). On states it would agree only where r's information
   determines the state, the analogue of question D11. For a fixed policy, the sophisticated EFE
   is a linear metric on the record augmentation (`sophFixed_eq_linear`), as the plan's
   "V = c + K_π V" says.
3. **The logarithm.** Mathlib's `Real.log 0 = 0` gives the right value of w · log w at 0 but a
   finite KL where it should be infinite (question I2). The kernel cannot evaluate `Real.log`, so
   exact examples need weights that are powers of 2 and a transfer (decision 7, amendment).
4. **Risk and entropy are not linear.** Their list forms must merge equal observations before the
   logarithm is applied (`FinDist.normal`); the linear quantities of the framework never needed
   this. `Meas` is merged by construction but not computable.
5. **Ω reads the others' policies but not r's own.** The observation model is relative to the
   believed behaviour of the other players, as the belief is (decision 4, amendment).
6. **Classical and sophisticated EFE differ for the same policy.** In the example "look, open door
   0" has classical EFE 3 and sophisticated EFE 4: the risk of the mixture of observation laws is
   at most the mean of the risks (convexity of KL). Which quantity a framework statement means
   must be said each time (`NAMES.md`).
7. **An EFE human needs its record in the analyst's state.** The plan's first role of the EFE is
   believed behaviour of a human (Section 5.11, "Role"). Its rule reads the human's record, so it
   is a policy of the record augmentation, not of the analyst's model, unless the human's
   information map already carries the record (decision 12 allows that). A goal of this kind has
   a preference distribution as its meaning, a second kind of meaning in `GoalFamily` beside the
   utility goals of `notes/assistance.md`.

**Main session, at the review (18 December 2026).** Reviewed and accepted as the specification of
phase 2. The questions without a default are registered as C41 (I1) and C42 (I2) in
`notes/questions.md`; the normative parameters of Section 5.3 are recorded as pending entries in
`notes/normative-parameters.md`, Section 6. References to "Stage 9.1" and "Stage 9.3" were
corrected to tasks 9.1 and 9.3. The citations of `SafeAgents/Metrics/Goals.lean` here and in the
trial followed the batch move of task 2.18 (19 December 2026).

---

## 8. Result (phase 2, 19 December 2026)

**Files.** `Trial/Mind/Inference.lean`: 926 lines, no `sorry`, no warning (13 s). It imports
`Trial.Mind.Belief` and `Mathlib.Analysis.SpecialFunctions.Log.Base` (for `Real.logb`; it
imports `Log.Basic`), and neither `Open.lean` nor an open file. `Trial/Mind/InferenceOpen.lean`:
65 lines, imports `Open.lean` and `Inference.lean`; one `sorry`, the statement
`sophFixed_eq_linear`, from which `sophFixed_eq_linear_efeCost` is derived. Both files are
untracked in the public tree.

**Tests.**

| Test | Result | Declarations |
|---|---|---|
| T1 | pass | `endBefore`, `obsLaw`, `predLand`, `predObs`; `obsLaw_update`; `obsLaw_mass` (from `nextOwn_mass_add_endBefore`) |
| T2 | pass | `fwdGo_append`, `fwdMass_snoc`, `beliefUpdate_mass`, `bayesFilter_snoc` (no recall); example: `filter_snoc`, `filter_snoc₂` |
| T3 | pass | `riskWith`, `entWith`, `efeCost` generic in `lg`; `riskList_eq`, `entList_eq`, `efeCost_list`; example: `costs` |
| T4 | pass | example: `soph_start` (2 and 4), `soph_choice` (look, then the door shown) |
| T5 | pass (statement and instance) | `sophFixed_eq_linear` stated (`sorry`); example: `sophFixed_eq_linear_start`, both sides 4 |
| T6 | pass | `sophProfile_readsInfo` (from `lift_readsInfo`) |
| T7 | pass | example: `classical_three` (2, 4, 3), `sophFixed_four` (4, and 3 < 4) |
| T8 | pass for the table; costs over ℝ not derived | `lg2_table`; `lg2_logb`: the table is `Real.logb 2` on 2^k and 2^−k for k ≤ 10, through the cast |
| T9 | pass | no statement splits cases on, or injects, the action or the information type; `fixedAug`, `efeMoveCost` and `sophProfile` test the owner of the event |

**The kernel's numbers.** All equal the hand computations of Section 1.3; the note needed no
correction.

1. The filter: at the start 1/2 on each door (`filter_start`); after looking and the bit b,
   certainty of door b (`filter_look`); after resting, 1/2 on each door (`filter_rest`); the
   forward masses at both records are non-zero (`fwd_mass_ne_zero`), so `bayesFilter_snoc`
   applies there (`filter_snoc`, `filter_snoc₂`). The filter is computed through `filterList` and
   `filterList_toFinsupp` (semiring forms, as `bayesFilter_apply`).
2. Costs: look 1, rest 2; after looking, the door shown 1 and the other 5; after resting, 2 and
   2; collecting 0. `soph` with `efeArgmin` (tie rule: the first of the least), fuel 2: look 2,
   rest 4; the rule looks and then opens the door shown.
3. `classicalEFE` with T = 3: "look, open the door shown" 2, "rest, open door 0" 4, "look, open
   door 0" 3; `sophFixed` of "look, open door 0": 4.
4. The instance of `sophFixed_eq_linear` at the start: 4 = 4, at fuel 4 (the rank of the start
   is 5; fuel 2 gives the same value).
5. Risk against 1/2 on "found" and 1/8 on "not found": 1 for certainty of "found", 1 for a fair
   chance (`risk_certain_fair`).

**Deviations from the specification.**

1. Names: `update` and `update_mass` are `beliefUpdate` and `beliefUpdate_mass`; `classical` is
   `classicalEFE`; new helpers `landAfter` (the law of the landing state after r's next action)
   and `obsAt`. The example's namespace is `SafeAgents.Mind.TwoDoors` (proposed: `Mind.EFE`).
2. `soph`, `sophFixed` and `sophProfile` take a cost function of the belief, the label and the
   action, with values in a module, not `lg` and p̃; the EFE is the case
   `fun β l a => efeCost σ r lg p̃ β l.1 a`. `sophFixed` takes the fixed policy as a function of
   the record and the label.
3. Computing forms in a semiring with `Inv` (`filterList`, `obsList`, `predLandList`,
   `predObsList`, `landList`, `obsAtList`, `efeCostList`, `sophList`, `classicalList`), each with
   an agreement lemma, so that the kernel evaluates ℚ without `Field ℚ`.
4. For the open statement: `fixedAug` (the fixed policy as a state policy of `withRecord`),
   `augActValue` (the value of r's move under `Staged.linear` there, factor 1, continuation 0),
   `efeMoveCost` with `efeMoveCostList` and `efeMoveCost_list`. `sophFixed_eq_linear` is stated
   for any cost, with `G.WF`, σ legal at the draws, the policy on the menus, non-zero forward
   mass, and the fuel hypothesis `rank x₀ ≤ n + 1 + rec.length`.
5. The ℝ form stops at the table (Section 5.4, item 4). Deriving `efeCostReal` at `Real.logb 2`
   needs the game over ℝ (its weights mapped through the cast) and lemmas that `nextOwn`,
   `endBefore`, the filter and the cost commute with the cast: more than a few lemmas. The gap
   is recorded here.
6. The import is `Log.Base`, not `Log.Basic`.

**Findings for Checkpoint 2.**

1. The identity of T5 does not depend on the EFE: it is stated for any cost of the belief, the
   label and the action. The route sketched in `InferenceOpen.lean` uses `bayesFilter_snoc` and
   `beliefUpdate_mass` (both proved here) and a decomposition of the linear value at r's next
   move, but not the filter theorem of task 5.2. If the route closes, the statement can leave
   the open file. It has not been carried out.
2. The fuel of `soph` must cover the rest of the play. A bound on the rank of the start minus the
   length of the record suffices. A bound on the ranks of the filter's support would not, since
   the rank law bounds the source states of moves and not their pre-event states.
3. Finding 6 of Section 7 holds on the example by the kernel: classical 3 against sophisticated
   4 for "look, open door 0".
4. Kernel practice: `∀ b : Fin 2` over an equality of lists of pairs found no `Decidable`
   instance, while `∀ b : Fin 2` over ≠ on ℚ or an equality of lists of ℚ did;
   `fin_cases b <;> decide +kernel` serves.

**Left undone.** The proof of `sophFixed_eq_linear`; the costs of the example over ℝ; an example
of `efeSoftmax` (over ℝ, which the kernel cannot evaluate).
