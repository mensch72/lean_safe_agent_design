# Active inference: specification of plan task 2.7 for any updating rule (draft, 19 December 2026)

Written before the trial file of the task (plan rule 35). Task 2.7 was first done on the other
branch of `notes/branch-merge-2026-12-19.md` (public commit `5f51507`: its
`SafeAgents/Mind/Inference.lean`, `Trial/Mind/InferenceOpen.lean` and its version of this note),
where the agent's belief is the Bayes posterior of that branch's own `SafeAgents/Mind/Belief.lean`.
On `main` the updating rule is a parameter of the agent (ruling 54) and the Bayes filter is one
candidate (`bayes`). On 19 December 2026 the user asked for task 2.7 to be ported to the general
case. This note keeps that version's structure and mathematics: the expected free energy (EFE) of
a policy in the agent's own model as risk plus ambiguity, the sophisticated recursion, the
classical EFE of a closed policy, the example of the two doors with its numbers. Every object
takes the updating rule as a parameter, on `main`'s `UpdateRule` and `Filter`. No statement of
`main` changes.

**Frame.** Plan task 2.7; plan Section 5.11, test case 1; Section 5.4; tasks 9.1 and 9.3;
decisions 4, 7 (with the amendment on irrational constants) and 12; L1, L9, L11, L12, L14;
rulings 23, 27, 46, 54, 61, 65, 79, 88, 92 to 95, 102, 112; questions C19 and D10;
`notes/mind.md` (Sections 2.1 to 2.6 and its Result); `notes/updating-axioms.md` (Sections 0,
1 and 8 to 11). Code read: `SafeAgents/Mind/Belief.lean` on `main`, the files of `5f51507` named
above, `SafeAgents/Core/Fin.lean` (`linValue`, `moveLaw`, `Succ`), `SafeAgents/CIRL/Belief.lean`
(values with a rule's belief carried forward). Literature as the plan cites it: Da Costa et al.
2020; Friston et al. 2021. The types of `ownObs`, `decBelief`, `predObs`, `riskWith`, `entWith`,
`efeCost`, `UpdateRule.ownInput` (it needs `[One K]`), `sophV`, `sophQ`, `sophPol`, `sophPolicy`,
`BelievesSuccessors`, `efeMoveCost`, `fixedValue`, `ownDraw` and the statement
`sophFixed_eq_linear` were elaborated in a scratch file outside both repositories against
`main`, and `ownInput_bayes`, `sophV_succ` (by `rfl`) and `sophPolicy_readsMind` were proved
there. The numbers are by hand.

**Method (rulings 46, 54, 112).** No axiom is required, kept or chosen. Updating rules,
decision rules and the two EFE quantities are candidates; the note states which results hold for
every updating rule, which need a named candidate axiom on rules, and which need `bayes`. A new
candidate axiom and a new rule transformer are added (Section 1.1); nothing is preferred.

Contents: 1. The step and its files. 2. Relation to `main` and to the earlier version.
3. Which results need which rule. 4. Tests. 5. Scalars and the logarithm. 6. Open points.
7. What is not in this step; size. 8. Findings.
9. Review by the main session.

Notation. r is the agent whose EFE is computed and G its own model (an AI player's model, or a
human's own model; the declarations do not distinguish). σ is the model's full state policy: the
others' believed behaviour and r's *self-model* (r's part). `see : Sensor S X Ω` is r's sensor
and Ω its readings. U is an updating rule (`UpdateRule S X K D Ω`). b is r's memory, which for a
rule on beliefs is the belief itself (`UpdateRule.toFilter`): a `FinDist K X` on the states
before a draw, as on `main`. At a decision r knows b, its event type e and its information state
β; its *decision belief* is d = `normalise (pendingBelief G b e β)`, on pre-event states. p̃ is
the preference distribution, positive weights on Ω; lg : K → K a logarithm and ex : K → K an
exponential, both parameters.

---

## 1. The step and its files

- `SafeAgents/Mind/Inference.lean`: everything marked def or P. It imports `SafeAgents.Mind.Belief`
  and `Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.logb`, `Real.log`, `Real.exp`). Namespace
  `Mind` (under `SafeAgents`), as `Belief.lean`; the example in `Mind.TwoDoors`. No `sorry`.
- `Trial/Mind/InferenceOpen.lean`: the statements marked S; imports
  `SafeAgents/Mind/Inference.lean`; nothing imports it. Deleted on 25 December 2026 (Section 1.2).
- Added since, all in `Trial/Mind/`: `Trial/Mind/InferenceCounter.lean`, `InferenceFixed.lean`,
  `SafeAgents/Mind/InferenceOcc.lean`, `Trial/Mind/InferenceTower.lean`, `InferenceBayes.lean`,
  `InferenceRule.lean` and `InferenceSelf.lean` (Section 10); `InferenceFuel.lean`, a horizon at
  least the largest rank for rules that read the menu only (`sophV_fuel_of_moves`);
  `Mind/InferenceReal*.lean` in `SafeAgents/` and `Trial/` (Section 7).

Marks: def; P (proved in phase 2); S (a statement that may stay `sorry`, in the open file).

### 1.1 Declarations of `SafeAgents/Mind/Inference.lean`

*The observation model.* The observation of an action is the reading of r's own move, and the
hidden state of the ambiguity term is the pre-event state of that move (Section 6.1). No policy
enters.

| Name | Type, in words | Mark | Plan |
|---|---|---|---|
| `ownObs G see e y a` | Ω(·∣y, a): the image of `G.land e y a` under `see e y a`, a `FinDist K Ω` | def | 5.11 ("derived from the landing kernel") |
| `ownObs_isProb` | a probability, given `G.WF`, the draw (e, y) charged by `G.pre` and a on the menu | P | L9 |
| `decBelief G b e β` | `normalise (pendingBelief G b e β)` | def | decision 4 |
| `decBelief_isPosteriorOf` | a posterior of `pendingBelief G b e β`, for b non-negative | P | L9 (c) |
| `predLand G b e β a` | q(x′∣a): `decBelief` bound with `G.land e · a` | def | 5.11 |
| `predObs G see b e β a` | q(ω∣a): `decBelief` bound with `ownObs G see e · a` | def | 5.11 |
| `predObs_isProb` | a probability where the pending mass is not 0, given `G.WF`, b non-negative, a on the menu at (e, β) | P | L9 |

*The cost* (rule-free; generic in lg; reference forms on `Meas`, computing forms on lists).

| Name | Type, in words | Mark | Plan |
|---|---|---|---|
| `riskWith lg p̃ q` | `q.sum fun ω w => w * (lg w - lg (p̃ ω))`; KL[q‖p̃] for `lg = Real.log` | def | 5.11 |
| `entWith lg q` | `-(q.sum fun _ w => w * lg w)` | def | 5.11 |
| `efeCostAt G see lg p̃ e d a` | for a belief d on pre-event states: the risk of `d.bind (ownObs G see e · a)` plus `d.expect` of the entropy of `ownObs G see e y a` | def | 5.11 |
| `efeCost G see lg p̃ b e β a` | c(b, a): `efeCostAt` at `decBelief G b e β` | def | 5.11 |
| `efeCostReal` | `efeCost` with `lg = Real.log` (noncomputable) | def | decision 7 |
| `efeCost_split` | risk plus ambiguity equals `-Σ q · lg p̃` minus (the entropy of q minus the expected entropy of Ω), for every lg | P | 5.11 (caution); task 9.1 |
| `riskList`, `entList`, `efeCostList`; `riskList_eq`, `entList_eq`, `efeCost_list` | list forms that merge equal readings by `FinDist.normal` before lg; equal to the reference forms | def; P | L1 |

*The own action as an input* (a candidate rule transformer; question C19).

| Name | Type, in words | Mark | Plan |
|---|---|---|---|
| `UpdateRule.ownInput r dec U` | at a reading that shows an action a of r (`dec ω = some (l, a)`), U under `σ.update r fun _ _ => FinDist.pure a`; elsewhere U; again an `UpdateRule` | def | C19; `bayesStepFree` |
| `ownInput_bayes` | `ownInput r dec bayes G σ see b ω = normalise (bayesStepFree G σ r see dec b ω)` | P | |
| `ownInput_bayes_update` | under `SeesOwnPlay G r see dec`, `ownInput r dec bayes` does not read r's part of σ (from `bayesStepFree_update`) | P | C19 |

*The sophisticated recursion* (any rule U; a field, for `normalise`). Generic in the cost
`cost : FinDist K X → S.E → S.B → S.A → V`, values in a module V, and the decision rule
`rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A`, which reads the memory, the event
type, the information state and the action values (as `mindPolicy`'s procedure, plus values).

| Name | Type, in words | Mark | Plan |
|---|---|---|---|
| `sophV G σ see U r cost rule n b` | the value of the memory b with n moves (of all movers) to go: 0 for n = 0; for n + 1 the expectation, under the draws of `normalise b`, of: at a draw (e, y) of r, the mean of `sophQ n b e β` under the rule's law at (b, e, β), β = `G.infoAt e y`; at another draw, the mean over σ and the landing of `sophV n` at `U G σ see b ω`, ω the reading | def | 5.11 |
| `sophQ … n b e β a` | G(a∣b): `cost b e β a` plus the mean, under `predObs G see b e β a`, of `sophV n (U G σ see b ω)` | def | 5.11 |
| `sophV_succ`, `sophQ_eq` | the defining equations (value consistency in the AI player's own predictive law, ruling 94 (a)) | P | |
| `sophFixed … pol n b` | `sophV` with the rule that ignores the values, `pol : FinDist K X → S.E → S.B → FinDist K S.A` | def | 5.11 ("fixed policy") |
| `soph_update` | `sophV` and `sophQ` under `σ.update r σ'` equal those under σ, if U at (G, see) does not read r's part (hypothesis `∀ b ω, U G (σ.update r σ') see b ω = U G σ see b ω`) | P | C19 |
| `soph_update_bayes` | the instance for `ownInput r dec bayes` under `SeesOwnPlay` | P | C19 |
| `BelievesSuccessors U` | **candidate axiom**: for `G.WF` and σ a policy at the draws, every state that `U G σ see b ω` charges is one move (`G.Succ`) from a state that b charges | def | new (ruling 112) |
| `bayes_believesSuccessors`, `predictOnly_believesSuccessors`, `partialBayes_believesSuccessors` | the three candidates satisfy it | P | |
| `resetAt_not_believesSuccessors` | `resetAt b₀` fails it, on `Forgetful` by the kernel (a reading of mass 0 from the terminal `sL`, b₀ the point mass at `s0`) | P | |
| `sophV_fuel` | under `G.WF`, the rule's laws on the menus and the pointwise form of `BelievesSuccessors` at (G, σ, see) (for `ownInput`, at the readings of moves on the menu): if b charges only states of rank below n, `sophV n b = sophV (n + 1) b` | P | finding 2 of the earlier version |
| `sophPol_consistent` | from `sophV_fuel`: at a horizon N at least every rank, the procedure computed at the start for the memory after a reading equals the one computed there (ruling 94 (b)) | P | ruling 94 |

*Decision rules* (candidates). By ruling 88 the rule of an AI player is soft; a rule that
maximises (here: minimises the EFE) is a reference point or a limit, never the rule of a robot.

| Name | Type, in words | Mark | Plan |
|---|---|---|---|
| `softWith ex` | on the menu at (e, β), the weights `ex (q a)` normalised | def | 5.11 |
| `softWith_isPolicy` | a policy on the menus (`Profile.IsPolicy`) where ex is positive | P | L11 |
| `efeSoftmax β` | `softWith fun t => Real.exp (-(β * t))`, over ℝ (noncomputable) | def | 5.11 |
| `leastOf`, `efeArgmin tie` | the reference rule: the tie rule's weight on the menu actions of least value; an optimum on r's information state (memory, e, β; ruling 65) | def | D10; ruling 88 |

*The rule as a policy* (any rule; route M of `notes/mind.md`, Section 2.5).

| Name | Type, in words | Mark | Plan |
|---|---|---|---|
| `sophPol n rule` | the procedure `fun b e β => rule b e β (sophQ n b e β)` | def | 5.7 |
| `sophPolicy n rule` | `mindPolicy G r (sophPol n rule) σ`, a state policy of `withMind G see (U G σ see)` | def | L11 |
| `sophPolicy_readsMind` | it reads the state only through the memory and r's information (from `mindPolicy_readsMind`) | P | L11 |
| `sophPolicy_isPolicyAtDraws` | a policy at the draws if the rule's laws are policies on the menus and σ is one (from `mindPolicy_isPolicyAtDraws`) | P | L11 |

*The classical EFE of a closed policy* (rule-free).

| Name | Type, in words | Mark | Plan |
|---|---|---|---|
| `ownDraw G σ r x` | the law of r's next draw (e, y) from x (mass below 1 where the play may end first): `linValue` with values in `Meas K (S.E × X)`, contribution δ_(e, y) at r's moves, factor 0 there and 1 elsewhere, as `occ` | def | L14 |
| `ownDrawLaw … x₀ k` | the law of r's (k + 1)-th draw: `ownDraw x₀`, then bound with σ, the landing and `ownDraw` | def | 5.11 |
| `obsAt … x₀ k` | the law of the reading of r's (k + 1)-th move | def | 5.11 |
| `classicalEFE G σ see r lg p̃ x₀ T` | Σ_{k<T} the risk of `obsAt k` plus the mean of the entropy of `ownObs` under `ownDrawLaw k` and σ (with a fixed number of r's moves, the G(π) of the plan's bridge) | def | task 9.1; bridge |
| `ownDrawList` (by fuel), `classicalList`; agreement lemmas | the computing forms (`linValue_eq`) | def; P | L15 |

*The linear form of a fixed procedure.*

| Name | Type, in words | Mark | Plan |
|---|---|---|---|
| `efeMoveCost cost r` | on moves of `withMind G see (U G σ see)`: at r's moves the cost at the memory of the draw, its event type, r's information state and the action; 0 elsewhere | def | L12 |
| `fixedValue … pol` | `linValue` on that form under `mindPolicy G r pol σ`, weight 1, contribution `efeMoveCost`, factor 1, continuation 0 | def | 5.4 |

The example (Section 1.3) is P by the kernel.

### 1.2 Statements that were open in `Trial/Mind/InferenceOpen.lean`

*Status (25 December 2026): both are settled, and the file is deleted. The first is false, also with
the hypothesis added in phase 2 (`not_sophFixedEqLinear`), and holds with one of three repairs; the
second is proved (`sophFixed_eq_linear_bayes`). Section 10, "Open (S)".*

| Name | Type, in words | Mark | Rests on |
|---|---|---|---|
| `sophFixed_eq_linear` | for **every** rule U: if each memory is the belief given the memory on `withMind G see (U G σ see)` under `mindPolicy G r pol σ` from (x₀, b₀) (`IsBeliefAt … Prod.snd Prod.fst id`), with `G.WF`, σ a policy at the draws, `pol` a policy on the menus and n at least the rank of x₀, then `fixedValue … pol (x₀, b₀) = sophFixed … pol n b₀`. *Corrected in phase 2 (Section 10, correction 1): false as stated; the open file adds the pointwise form of `BelievesSuccessors`* | S | a new statement (value consistency in the path law, ruling 94 (a)); phase 2 tries it by induction on the rank with `linValue_eq` |
| `sophFixed_eq_linear_bayes` | the hypothesis for `ownInput r dec bayes` under `SeesOwnPlay`, b₀ the point mass at x₀ | S | `Filter.exact`, `fwd_factor` (task 5.2; both proved, `SafeAgents/Mind/BeliefExact.lean`, `BeliefFactor.lean`) |

Its instances on the example, by the kernel, go into `Inference.lean` (Section 1.3).

### 1.3 The worked example (over ℚ by the kernel, logarithm to base 2): two doors

- **Moves.** Nature puts the reward behind door θ ∈ {0, 1}, 1/2 each (one draw at the start).
  r looks or rests; the landing of this move draws a bit: θ after looking, a fair coin after
  resting. r opens door 0 or 1; the landing records whether the reward was found. The play
  ends. Three moves; the rank of the start is 3. (In the earlier version the bit was drawn by a
  chance move after the landing and read in r's next label, and a last move of r collected; on
  `main` the observation of an action is the reading of its own move, so the bit and the find are
  drawn in the landings, and the numbers stay the same.)
- **Sensor and information.** r's information state shows the phase only. The sensor shows, at
  r's moves, the label and the action (`SeesOwnPlay` with the first component as `dec`) and the
  bit or the find in the landing; nature's move shows nothing. So the bit reaches r only through
  its memory, and the rules differ.
- **Preferences.** p̃ is 1/4 on each reading that shows a bit, 1/2 on "found", 1/32 on "not
  found", 1 elsewhere. Every argument of lg is a power of 2; lg is a table of base-2 exponents
  (`lg2`), as before, with `lg2_logb` (the table is `Real.logb 2` on 2^k and 2^−k, k ≤ 10).
- **Costs (rule-free, at the decision beliefs).** At the first decision: looking has risk 1 and
  ambiguity 0, cost 1; resting risk 1 and ambiguity 1 (the coin is drawn in the landing), cost 2.
  At the second, with a certain belief about θ: the right door 1, the other 5; with the belief
  1/2, 1/2: either door 2.
- **What the kernel evaluates** (b₁ the memory after nature's move, 1/2 on each door).
  1. `bayes` with the uniform self-model, and `ownInput r dec bayes` with any self-model: the
     reference rule `efeArgmin` (first of the least) gives `sophQ` look 2, rest 4, as before;
     the soft rule `softWith` with ex(t) = 2^(−t) (precision ln 2 per bit) gives look 38/17
     (the doors weighted 16/17 and 1/17 after looking), rest 4. The soft law at the first
     decision, proportional to 2^(−38/17) and 2^(−4), is irrational and not evaluated.
  2. `bayes` with the self-model "look, open the door shown": after resting the belief is the
     zero measure, so `sophQ` rest is 2 + 0 and ties look (2) (finding 3).
  3. `ownInput r dec predictOnly`: look 3, rest 4 (after looking, the belief keeps 1/2 on each
     door). `noUpdate` from b₁: `sophQ n` gives look 1 + n and rest 2 + n (the values grow with
     the horizon; `sophV_fuel` fails).
  4. `classicalEFE` with T = 2: "look, open the door shown" 2, "rest, open door 0" 4, "look,
     open door 0" 3; `sophFixed` of "look, open door 0" under `bayes` 1 + (1/2 · 1 + 1/2 · 5) = 4.
  5. Instances of `sophFixed_eq_linear` for "look, open door 0": `bayes` from the start, 4 = 4;
     `ownInput r dec predictOnly`, 3 = 3 (its belief is correct given its coarse memory);
     `noUpdate` with the start memory b₁ (not a belief given the memory), `fixedValue` 1 against
     `sophFixed` n at horizon n (3 at the rank of the start).
  6. With p̃ 1/2 on "found" and 1/8 on "not found", certainty of "found" and a fair chance both
     have risk 1 (the risk term prefers an outcome law near p̃).

---

## 2. Relation to `main` and to the earlier version

**Reused from `main` unchanged.** `Sensor`, `SeesOwnPlay`, `pendingBelief`, `normalise`,
`normalise_isPosteriorOf`, `predict`, `bayesStep`, `bayesStepFree`, `bayesStepFree_update`,
`update_update`, `UpdateRule`, `UpdateRule.toFilter`, the candidates `bayes`, `noUpdate`,
`predictOnly`, `resetAt`, `partialBayes`, `AgreesAtPositive`, `withMind`, `withMind_wf`,
`mindPolicy`, `mindPolicy_readsMind`, `mindPolicy_isPolicyAtDraws`, `IsBeliefAt`, `Forgetful`
(`SafeAgents/Mind/Belief.lean`); `linValue`, `linValue_eq`, `moveLaw`, `Succ`, `StatePolicy.update`,
`Profile.IsPolicy`, `FinDist.normal`, `toFinsupp_normal` (core); `Filter.exact` and
`fwd_factor` in the open file only.

**New.** The observation model, the cost and its split, `UpdateRule.ownInput`, the recursion
`sophV`/`sophQ` with its lemmas, the candidate axiom `BelievesSuccessors` with its verdicts, the
rules, `sophPol`/`sophPolicy`, the classical EFE, the linear form, the example.

**From the earlier version, carried over in form.** `riskWith`, `entWith`, the list forms and
their lemmas, `efeCostReal`, `leastOf`, `efeArgmin`, `efeSoftmax`, `classicalEFE` (now over r's
draws), `lg2`, `lg2_table`, `lg2_logb`, the example's numbers; the generic cost and module of its
deviation 2; `sophFixed`; the statement `sophFixed_eq_linear` (now with the hypothesis that
memories are beliefs).

**From the earlier version, not carried over** (each with the reason):

| Declarations of `5f51507` | Reason |
|---|---|
| `endStaged`, `endBefore`, `obsLaw`, `obsLaw_update`, `obsLaw_mass`, `nextOwn_mass_add_endBefore` | the observation there was r's next label or the end; on `main` it is the reading of r's own move (`ownObs`), which reads no policy, and the end of the play is no observation of an action |
| `fwdGo_append`, `fwdMass_snoc`, `beliefUpdate`, `beliefUpdate_mass`, `bayesFilter_snoc`, `filterList` | the record filter of that branch; on `main` the update is the rule U, and for `bayes` the counterparts are proved (`fwd_append`, `Filter.history_isBayes`, `normalise_bayesStep_normalise`) |
| `sophProfile`, `sophProfile_readsInfo`, `lift_readsInfo` | a profile of the record augmentation; on `main` the procedure is `mindPolicy` on `withMind` (route M); a profile on route I (`augmentInfo`) is not stated |
| `soph_choice` with `efeArgmin` as r's rule | ruling 88: the argmin is a reference point; its values stay (item 1 above), the AI player's rule is soft |
| `sophFixed_eq_linear` for the Bayes filter alone | for a general rule it is false (`noUpdate`, item 5); it carries over with the hypothesis `IsBeliefAt` and, by Section 10 (correction 1), the pointwise form of `BelievesSuccessors` |
| `fixedAug`, `augActValue`, `efeMoveCost` on the record augmentation | replaced by `mindPolicy` and `linValue` on `withMind` |
| the fuel bound "rank of the start minus the length of the record" | replaced by "every rank charged by the memory", and only under `BelievesSuccessors` (fails for `noUpdate`) |

**Considered and not used.** `reachableBeliefs`: `sophV` is a recursion on beliefs with a
horizon, a tree, so it needs no list of beliefs and no equality of beliefs as a key; for rules
with `BelievesSuccessors` the beliefs it reads charge only states reachable from the memory. A
`Staged` recursion: action values at a belief mix states (finding 2 of the earlier version,
unchanged). `SafeAgents/CIRL/Belief.lean` (`beliefValue`): a linear metric on a belief form for
utility goals; the EFE's cost is not linear in the belief, so it is not an instance.

**Would need a change of `main`: none found** (the scratch check above compiled against it).

---

## 3. Which results need which rule

| Result | Holds for | Needs |
|---|---|---|
| observation model, cost, `efeCost_split`, list forms, classical EFE, item 6 | every rule (rule-free) | — |
| `sophV_succ`, `sophQ_eq` (value consistency in r's own predictive law) | every rule | — |
| `sophPolicy_readsMind`, `sophPolicy_isPolicyAtDraws`, `softWith_isPolicy` | every rule | rule's laws on the menus; ex positive |
| `soph_update` (r's self-model does not matter) | rules that do not read r's part at (G, see) | for `ownInput r dec bayes`: `SeesOwnPlay` (proved); `noUpdate` (trivially); `predictOnly`, `partialBayes λ` read it (by hand) |
| `sophV_fuel`, `sophPol_consistent` (ruling 94 (b) at a fixed horizon) | rules with `BelievesSuccessors` (pointwise) | `bayes`, `predictOnly`, `partialBayes λ` (proved); fails for `noUpdate` (item 3) and `resetAt b₀` (`Forgetful`) |
| `sophFixed_eq_linear` (ruling 94 (a) in the path law) | rules whose memories are beliefs given the memory and that believe only successors (Section 10, correction 1) | a first belief without negative weights (`sophFixed_eq_linear_of_nonNeg`); without that it is false (`not_sophFixedEqLinear`). Proved for `ownInput r dec bayes` (`sophFixed_eq_linear_bayes`); fails for `noUpdate` (item 5) |
| the example's choice "look, then the door shown" | `bayes` (uniform self-model), `ownInput r dec bayes` | `ownInput r dec predictOnly` prefers looking (3 < 4) without using the bit |

`BelievesSuccessors` and `AgreesAtPositive` are independent: `predictOnly` satisfies the first and
fails the second (`predictOnly_not_agreesAtPositive`, on `main`); `resetAt b₀` satisfies the second
(`resetAt_agreesAtPositive`, on `main`) and fails the first. `PathConsistent` is the property of a
rule behind the hypothesis of `sophFixed_eq_linear` (the route of `Filter.exact`); no implication
is stated in this step.

---

## 4. Tests

| Test | What phase 2 shows if it passes | What would show that a change is needed | Bears on |
|---|---|---|---|
| T1. Observations from the form | `ownObs`, `predObs` from the sensor and the landing kernel; `ownObs_isProb`, `predObs_isProb` | an observation that needs a datum beyond the sensor | decision 12 |
| T2. Any rule | every definition takes U; the rows "every rule" of Section 3 proved | a definition that needs `bayes` | ruling 54 |
| T3. Risk and ambiguity | `efeCost` generic in lg; `efeCost_split`; the costs of the example | a cost not expressible on `FinDist` | 5.11 |
| T4. The recursion | `sophQ` on the example for five rules (items 1 to 3) | a recursion that needs records or keys | 5.11 |
| T5. A fixed procedure is linear | `sophFixed_eq_linear` stated; its instances (item 5) | a fixed-procedure value that is no `linValue` on `withMind` | 5.4; L12 |
| T6. The rule is a policy | `sophPolicy_readsMind`, `sophPolicy_isPolicyAtDraws` | a rule that is no procedure of `withMind` | L11 |
| T7. Classical and sophisticated | 3 against 4 (item 4) | none expected | task 9.1 |
| T8. The logarithm | the table and `lg2_logb` | as before | decision 7 |
| T9. No case splits | as in `notes/mind.md` | more than a few such statements | L3 |

---

## 5. Scalars and the logarithm

| Declarations | Scalars |
|---|---|
| `ownObs`, `ownDraw`, `ownDrawLaw`, `obsAt`, `efeMoveCost`, `fixedValue`, list forms | a semiring |
| `decBelief`, `predLand`, `predObs`, `sophV`, `sophQ`, `ownInput` with `bayes`, `softWith` | a field (`normalise`) |
| `riskWith`, `entWith`, `efeCostAt`, `efeCost`, `efeCost_split`, `classicalEFE` | a commutative ring with lg |
| `efeArgmin`, `BelievesSuccessors` and its verdicts, `sophV_fuel` | the generic linearly ordered field |
| `efeCostReal`, `efeSoftmax` | ℝ |
| example | ℚ by the kernel with the table; `lg2_logb` by the cast to ℝ |

What a generic ordered field allows and what needs ℝ, and the options (a) to (d) for the
logarithm, are those of the earlier version (its Section 4), unchanged: (a) ℝ with `Real.log` for
the EFE proper, (b) definitions generic in lg, (c) divergences of order 2 as other candidates (not
written), (d) exact examples with powers of 2. The same holds for ex: a generic field has no
exponential, so `softWith` takes ex as a parameter, `Real.exp` over ℝ; with the EFE in bits,
ex(t) = 2^(−t) is the softmax of precision ln 2, rational at integer values.

---

## 6. Open points

### 6.1 Open points with a working default

| Point | Working default | Source |
|---|---|---|
| What an observation is | the reading of r's own move; the readings of other moves update the memory and carry no cost | decision 12; `notes/mind.md`, 2.1 |
| The hidden state of the ambiguity term | the pre-event state of r's move; Ω(·∣y, a) from the landing kernel (with the landing state the term vanishes, finding 1) | 5.11 |
| The belief | r's memory under its rule U; at a decision, `decBelief` (conditioning on (e, β) by `pendingBelief`) | rulings 23, 54 |
| r's self-model | σ's part for r, passed to U as it is; the own action as input is the rule `ownInput r dec U` | C19 (default (a) on `main`) |
| The logarithm | (a) for the EFE proper, written as (b); (d) for exact examples | 5.11; decision 7 |
| The exponential of a soft rule | a parameter ex; `Real.exp` over ℝ; 2^(−t) in the example | 5.11; decision 7 |
| The preference distribution | positive weights on Ω, the same at every move, not normalised | 5.11 |
| The horizon | n moves of all movers; at least every rank charged by the memory | 5.11 |
| Ties of the reference rule | a parameter; the example takes the first | D10 |
| Discounting | none; a weight per move as in `linValue` is a choice to revisit | ruling 27 |
| Probability zero | product forms; `decBelief` is the zero measure where the pending mass is 0 | ruling 79 |

### 6.2 Questions without a working default (rule 36)

Registered in `notes/questions.md` on `main` as C38 and C39 (19 December 2026). None blocks the
step.

- **C38. What does the end of the play cost in the classical EFE?** (the earlier version's I1,
  restated). In `sophV` the question no longer arises: the observation of an action is the
  reading of its own move, which always exists. In `classicalEFE` the law of the reading of r's
  (k + 1)-th move has mass below 1 where r may have fewer moves. Options: (a) a reading for "no
  further move of r" with its own preference weight (the earlier form); (b) the sub-probability
  as it is (the risk sums over the readings that occur); (c) the end as a state of the form with
  a move and a reading of its own (a change of the model). *Proposal:* (b), which needs nothing
  new; the example has a fixed number of r's moves. First needed: task 9.1.
- **C39. Preferences of weight zero in the risk term** (the earlier version's I2, unchanged).
  With `Real.log 0 = 0`, KL against a p̃ that is 0 on a reading of positive probability is
  finite. Options: (a) a named hypothesis that p̃ is positive on every reading that can occur;
  (b) values in `EReal` or `WithTop`; (c) a large finite penalty, a normative parameter.
  *Proposal:* (a). First needed: task 9.1.

### 6.3 Normative parameters left free (for `notes/normative-parameters.md`)

p̃ (the AI player's goal where the EFE drives its rule, descriptive for a human); ex, with the
precision β (with the soft rule the base of lg and β are one parameter); the decision rule (soft;
the argmin only as a reference); the tie rule of the reference; the horizon n; the updating rule
U (ruling 54); **new**: r's self-model, read by the rules that read it; what counts as an
observation and as the hidden state (descriptive, the analyst's).

### 6.4 Choices to revisit

1. The observation of an action is the reading of its own move. Alternatives: the readings up to
   r's next decision (the earlier version's "next label"); a cost at every move.
2. The hidden state is the pre-event state of r's move.
3. U receives the model's σ with r's self-model; the own action as input is a rule transformer,
   not built into `sophV`.
4. The horizon counts moves of all movers; no discounting; costs only at r's moves.
5. The example: the bit and the find drawn in the landings; r's information shows the phase
   only; nature's draw kept, so that `sophV` meets a move of another mover.
6. `classicalEFE` over r's draws through `linValue`, with a list form by fuel for the kernel.

---

## 7. What is not in this step

- **Task 9.1**: the information reading of `efeCost_split` (I ≥ 0 needs lg = log), convexity of
  the classical EFE in expected totals, "classical ≤ sophisticated" in general, active inference
  as a human model in an analyst's model (`sophPolicy` with `efeSoftmax` as believed behaviour,
  p̃_g for each goal; the definitions already take any mover r).
  *Status (25 December 2026, `Mind/InferenceReal*.lean` in `SafeAgents/` and `Trial/`, with the real
  logarithm).* The cost of one step is minus the expected log-preference of the reading minus the
  expected information about the state (`efeCostAt_eq_info`), which is never negative, and 0 exactly
  if reading and state are independent. Where the state counts the agent's moves (`CountsMoves`),
  the classical value is a convex function of expected totals of linear metrics
  (`classicalEFE_eq_efeOf`, `efeOf_convexOn`); positive preference weights with a sum of at most 1
  are needed only for the sign of the risk, not for convexity. For a fixed behaviour and beliefs
  that are exact at the agent's own moves (`ExactAtDraws`), the mean of the costs at these beliefs
  is the classical value plus another expected information: that of the reading about what the agent
  knows and does, its label, the event type and the action (`sum_cost_eq_classicalEFE_add_info`). So
  the classical value is not larger, over a number of moves that the agent surely makes
  (`classicalEFE_le_sum_cost`). That the beliefs of `bayes` are exact in this sense is not proved
  in Lean. As a model of a human with a goal, `efeGoalPolicy` is a policy of full support. Which
  of two actions has the lower cost of one step is decided by the chance of the goal and the
  information together (`efeCostAt_lt_iff`), so an action that only looks can have a lower cost
  than one that reaches the goal (`LookGo.go_lt_look_iff`: exactly if the preference factor of the
  goal is below 2 there). No theorem compares the probabilities that `efeGoalPolicy` gives to two
  actions; with more than one step left they also read the later costs.
- **Task 9.3** (satisficing active inference; since done, `notes/aspiration.md`, Section 9); the
  limit of `efeSoftmax` as β grows (the reference rule as a limit, ruling 88; still open).
- **Stage 5**: the filter theorem (task 5.2; the proof of `sophFixed_eq_linear_bayes` does without
  it, Section 10); the
  partially observed decision problem (task 5.3), for which `sophV` is a candidate form.
- Readings of probability zero beyond the product form (ruling 93: lexicographic beliefs first;
  `lexBayes` is not on `main` yet); continuous states; learning; any change of the core or of
  another trial file. `Trial/README.md`, `NAMES.md` and the audit are the main session's.

**Size of phase 2 (estimate).** `Inference.lean`: about 60 declarations and 1000 to 1300 lines
with the docstrings of ruling 102 (the earlier file had 926 lines with short docstrings); the
longest proofs are `sophV_fuel`, `bayes_believesSuccessors` and the agreement of `ownDrawList`,
the longest data the example. `InferenceOpen.lean`: two statements, under 100 lines with a proof
attempt. About four hours. Risks: kernel evaluation of `normalise` over ℚ (the earlier version
needed list forms in a semiring with `Inv`), the size of the five-rule evaluations, and
`sophV_fuel` (it may need non-negativity hypotheses).

---

## 8. Findings

1. **On `main` the ambiguity term comes from the landing kernel of r's own move.** A reading is
   a function of the move, so with the landing state (or the whole move) as hidden state Ω is a
   point mass and the term vanishes; with the pre-event state it is the entropy of the reading
   under the landing kernel (the coin of resting). This transposes finding 1 of the earlier
   version, where the term came from chance moves between the landing and r's next label.
2. **The recursion runs on beliefs, not records.** On `main` the memory is the belief and the
   rule maps beliefs to beliefs, so `sophV` needs neither records nor keys; it is still not a
   `Staged` recursion.
3. **The self-model matters for counterfactual actions.** With `bayes` and a self-model that
   excludes an action, the belief after that action is the zero measure and its continuation
   value 0 (item 2: rest ties look at 2); the own action as input (`ownInput`) restores 4 against
   2. The EFE of an action needs the action as an input of the update, or a self-model with full
   support.
4. **Value consistency has two readings here.** In r's own predictive law it holds for every
   rule by definition; in the path law it needs memories that are beliefs given the memory, and
   fails for `noUpdate` (1 against 3). By phase 2 (Section 10, correction 1), beliefs given the
   memory do not suffice either; the statement also needs that the rule believes only successors and
   that the first belief has no negative weight (`sophFixed_eq_linear_of_nonNeg`,
   `not_sophFixedEqLinear`).
5. **A horizon that covers the play exists only for some rules.** Under `BelievesSuccessors` the
   values stop changing once the horizon passes every rank; under `noUpdate` they grow with the
   horizon in the example (`sophQ_noUpdate`, up to 2; without bound [by hand]). The new axiom and
   `AgreesAtPositive` are independent.
6. **Ω reads no policy on `main`.** The others' believed behaviour enters only through the
   update, which is rule-dependent (finding 5 of the earlier version: Ω read the others' policies).
7. **Ruling 88 changes the example's rule, not its numbers.** The argmin values 2 and 4 are a
   reference; the soft rule gives 38/17 and 4, and its first law is irrational.
8. Findings 3, 4 and 6 of the earlier version (the logarithm in the kernel; risk and entropy are
   not linear; classical and sophisticated EFE differ, 3 against 4) hold unchanged.

Added on 26 December 2026:

* **Preferences about states.** Here the agent prefers perceptions. If it prefers states, the risk
  is the risk on perceptions plus the mean distance of the predicted and the preferred law of the
  state given the perception (`Mind.riskStates_eq`), so it is never smaller, and both are equal
  exactly if these two laws agree for every perception that can occur (`Mind.riskObs_le_riskStates`,
  `Mind.riskObs_eq_riskStates_iff`). The two versions can order two actions the other way round
  (`Mind.ThreePlaces.order_reversed`). Assumed: the preferred law gives a positive weight to every
  state that can occur (`Trial/Mind/VersionsRiskStates*.lean` **[Lean]**).
* **Costs by time** (`Trial/Mind/VersionsCostTime*.lean` **[Lean]**). The classical value adds up
  the costs of the first `T` own moves. Let each cost count by the time of its move, with a factor
  for each unit of time (`Mind.CostTime.timeEFE`). It is again at most the mean cost at the beliefs,
  discounted by the time, if the agent knows the time and has on average at most one own move at
  each time (`timeEFE_le`), which holds if time passes from each own move to the next
  (`drawsAt_mass_le`). In an example the two counts order two policies differently
  (`PutOff.counts_differ`). The present bound does not need that the agent surely makes `T` moves
  (`classicalEFE_le_of_fewer`).
* **Beliefs that are a little wrong** (`Trial/Mind/VersionsBeliefError*.lean` **[Lean]**). Let `t`
  be the mean distance between the beliefs that the agent has and the right ones, as the sum of the
  differences of all weights. The mean cost that it computes is then off by at most a constant times
  `t` minus `t log t` (`Mind.BeliefError.mean_cost_sub_le`, `classicalEFE_le_add_error`). A constant
  times `t` is not always enough (`not_LinearBound`); it is if nothing that can be perceived is
  unlikely under either belief (`cost_sub_le_linear`).
* **What is perceived of the moves of others** (`Trial/Mind/VersionsOthersSeen.lean` **[Lean]**). If
  this counts in the cost of an action, too, up to the agent's next move, the cost is the present
  one in a model that merges all moves up to then (`Mind.OthersSeen.efeCost_merged`); its plays end,
  too (`merged_rankLaw`).

---

## 9. Review by the main session (19 December 2026)

Read against `main` at `01ecb55`. The specification changes no statement of `main` and contradicts
no ruling of it: the decision rule is soft and the argmin a reference only (ruling 88); updating
rules are candidates and every result names the rule or the candidate axiom it needs (rulings 54
and 112); the belief at a decision is conditioned by `pendingBelief` as in `Belief.lean` (ruling
23); values at probability zero use the product forms (ruling 79). Changes made in the review:
the two questions are numbered C38 and C39 (C39 to C42 are free on `main`) and registered in
`notes/questions.md`; the four normative parameters of Section 6.3 that were not listed yet are
rows N23, N24, C12 and C13 of `notes/normative-parameters.md`. Phase 2 may start as specified.
Remarks for it: the statements that do not need `bayes` take any `UpdateRule`, and a statement
whose proof uses the default law type of `Inputs` is stated for the generic one where the same
proof goes through; the example's numbers by hand are checked by the kernel, and a number that
differs is reported, not adjusted.

---

## 10. Result (phase 2, 19 December 2026)

**Files.** `SafeAgents/Mind/Inference.lean`: 2303 lines, 130 declarations (71 theorems), no `sorry`,
no warning in `scripts/check.sh` (about 65 s, the example about 40 s of it); `check_argdocs`:
0 of 960 arguments without an entry. `Trial/Mind/InferenceOpen.lean`: 108 lines, the two
statements with `sorry`; 0 of 56 arguments without an entry. No change of `main` was needed;
every general statement is over the generic law type `D`.

**Proved for every rule** (any `UpdateRule`). The observation model (`ownObs_isProb`,
`decBelief_isPosteriorOf`, `predObs_isProb`); the cost (`efeCost_split`, `riskList_eq`,
`entList_eq`, `efeCost_list`); `ownInput_bayes`, `ownInput_bayes_update`; `sophV_succ`,
`sophQ_eq`; `soph_update`, `sophQ_update` (for a rule that does not read r's part, Section 3),
`soph_update_bayes`; `sophV_fuel`, `sophV_fuel_le`, `sophQ_fuel_le`, `sophPol_consistent` (under
`G.RankLaw` and the pointwise form of `BelievesSuccessors`, with no hypothesis on menus or signs);
`softWith_isPolicy`;
`sophPolicy_readsMind`, `sophPolicy_isPolicyAtDraws`; `linList_eq`, `ownDrawList_toFinsupp`,
`fixedValue_eq_linList`; the occupation measure through linear metrics
(`linearCombination_occ`, `map_fibre_apply`, `mass_map_fibre`, `linList_congr`, `linList_zero`).

**The candidate axiom.** `bayes`, `predictOnly` and `partialBayes λ` satisfy `BelievesSuccessors`
(`bayes_believesSuccessors`, `predictOnly_believesSuccessors`, `partialBayes_believesSuccessors`);
`resetAt` fails it on `Forgetful` (`Forgetful.resetAt_not_believesSuccessors`) and `noUpdate` on
the two doors (`TwoDoors.noUpdate_not_believesSuccessors`, through `sophV_fuel`).

**Open (S).** `sophFixed_eq_linear`, now with the hypothesis `hU` (correction 1 below), and
`sophFixed_eq_linear_bayes`, unchanged (it rests on `Filter.exact` and `fwd_factor`). No proof was
attempted beyond the statements.

*Status (25 December 2026).* `sophFixed_eq_linear` as stated is false [proved in Lean:
`not_sophFixedEqLinear`, `Trial/Mind/InferenceCounter.lean`]: it fails at the horizon
`n = G.rank x₀` if the list `b₀` has entries that cancel, since `hU` reads the list (`Charges`) and
`hbel` the measure. Three repairs are proved in `Trial/Mind/InferenceFixed.lean`, through the
occupation measure (`SafeAgents/Mind/InferenceOcc.lean`) and the tower law for posteriors
(`Trial/Mind/InferenceTower.lean`): every state that `b₀` lists has a rank at most `n`
(`sophFixed_eq_linear_of_rank_le`), or `hU` reads the measures (`sophFixed_eq_linear_of_support`),
or `b₀` is non-negative (`sophFixed_eq_linear_of_nonNeg`). `sophFixed_eq_linear_bayes` is proved,
unchanged, in `Trial/Mind/InferenceBayes.lean`, without `Filter.exact` and `fwd_factor`. The same
holds for a decision rule that reads the action values on the menu only, as a soft rule does
(`sophV_eq_linear_bayes`, `InferenceRule.lean`), and for plain `bayes` if r's self-model gives a
weight other than 0 to every action played (`sophFixed_eq_linear_bayes_self`, `InferenceSelf.lean`),
which is needed (`TwoDoors.fixed_bayes_uncovered`).

**The kernel's numbers against Section 1.3** (all in `Mind.TwoDoors`).

| Item | By hand | Kernel | Theorem |
|---|---|---|---|
| costs | 1, 2; 1, 5; 2, 2 | 1, 2; 1, 5; 2, 2 | `cost_first`, `cost_second` |
| 1 | `bayes`, reference rule: look 2, rest 4 | 2, 4 | `sophQ_bayes_argmin` |
| 1 | soft rule: 38/17, 4 | 38/17, 4 | `sophQ_bayes_soft` |
| 1 | value of the start 2 | 2 | `sophV_bayes_start` |
| 1 | `ownInput r dec bayes`, self-model "look, open door 0": 2, 4 | 2, 4 | `sophQ_ownInput_bayes` |
| 2 | self-model "look, open the door shown": 2, 2 | 2, 2 | `sophQ_bayes_lookShown` |
| 3 | `ownInput r dec predictOnly`: 3, 4 | 3, 4 | `sophQ_ownInput_predictOnly` |
| 3 | `noUpdate`: 1 + n, 2 + n | the same for n ≤ 2 | `sophQ_noUpdate` |
| 4 | classical: 2, 4, 3 | **1**, 4, 3 | `classicalEFE_values` |
| 4 | classical on the codes alone | 2, 4, 3 | `classicalEFE_out` |
| 4 | `sophFixed`, `bayes`, "look, open door 0": 4 | 4 | `sophFixed_bayes_lookOpen0` |
| 5 | `bayes`: 4 = 4 | 4, 4 | `fixed_bayes` |
| 5 | `ownInput r dec predictOnly`: 3 = 3 | 3, 3 | `fixed_ownInput_predictOnly` |
| 5 | `noUpdate` from (start, b₁): 1 against 3 | 1, 3 | `fixed_noUpdate` |
| 5 | `noUpdate` from (start, `bStar`), a belief given the memory | 3 against 111/64 | `fixed_noUpdate_occ` |
| 6 | 1, 1 | 1, 1 | `risk_certain_fair` |

One number differs, reported and not adjusted: the classical EFE of "look, open the door shown"
is 1, not 2 (correction 2).

**Corrections to the specification.**

1. *`sophFixed_eq_linear` as specified is false.* In `fixed_noUpdate_occ` all its hypotheses hold
   (`game_wf`, `unif_isPolicy`, `lookOpen0P_isPolicy`, the rank 3 of the start, and
   `noUpdate_isBeliefAt`), and the linear value 3 differs from the sophisticated value 111/64 at
   the horizon 3. `IsBeliefAt` conditions on the occupation measure of all times: under
   `noUpdate` the memory is the same at every state, so the belief given the memory is the
   normalised occupation measure `bStar` (terminal states included), and the recursion applies
   it at every move; its values 3 − 3 · (3/4)^n tend to 3 and never reach it. The statement in
   the open file adds the pointwise form of `BelievesSuccessors` (`hU`), under which a memory
   cannot recur along a play and the rank of the start is a sufficient horizon. (25 December: only
   for a `b₀` without entries that cancel, see the status above.) The row `sophFixed_eq_linear` of
   Section 3 and finding 4 hold with this hypothesis and a `b₀` without negative weights.
   `sophFixed_eq_linear_bayes` keeps its form: `ownInput r dec bayes` charges only successors at
   the readings of moves on the menu, the only readings that occur.
2. *The classical EFE on the readings of `see` counts the entropy of r's own action.* The sensor
   shows r its own play, so a reading contains the action. Under "look, open the door shown" the
   action at the second move varies with the bit, the law of that reading is 1/2 on each of two
   readings with "found", and the risk term is 0 instead of 1. The sophisticated EFE is not
   affected: within `predObs` the label and the action are fixed. With the sensor `seeOut` that
   shows the code alone and `prefOut` the values are those of Section 1.3. Which part of the
   reading the preference weights read in the classical EFE is open (task 9.1, next to C38).

**Deviations from Section 1.1.** `classicalEFE` is the list form itself, with a horizon for each
search of the next draw (`ownDrawList`, `ownDrawLaw`, `obsAt`); `ownDraw` (`linValue` in `Meas`)
is the reference, linked by `ownDrawList_toFinsupp`; there is no separate `classicalList`.
`UpdateRule.ownInput` needs `[One K]`. `soph_update` is two theorems (`soph_update`,
`sophQ_update`). `sophPol_consistent` is the equality of the procedures at two horizons above
every rank that the memory charges. `softWith` and `efeArgmin` take the memory as an argument
they do not read. Added: `pendingBelief_nonNeg`, `normal_sum_eq`, `sophV_zero`,
`succ_of_charges_bind`, `succ_of_charges_predict`, `succ_of_charges_bayesStep`,
`rank_lt_of_believesSuccessors`, `expect_eq_zero_of_not_charges`, `linList`, the occupation
lemmas, `Forgetful.not_succ_sL`; in the example `ex2` (2^(−t) at the integers, 1 elsewhere, a
table as `lg2`), `ex2_pos`, `soft_isPolicy`, `cost_eq`, `unif_isPolicy`, `lookOpen0P_isPolicy`,
`seesOwnPlay`, `seeOut`, `prefOut`, `bStar` and an instance of `DecidableEq (FinDist ℚ St)` by the
lists. The growth under `noUpdate` is checked for n ≤ 2, and the failure of `sophV_fuel` with the
fixed procedure "look, open door 0" from the certain belief at the second decision (2 against 3).

**Findings.**

9. The linear form of a fixed procedure needs more than memories that are beliefs given the
   memory: a memory that recurs at several times (correction 1).
10. With a sensor that shows r its own play, the classical EFE rewards an action that varies with
    the state, unless the preference weights read the action (correction 2).
11. The kernel's cost of `sophV` grows about 36-fold per move with the reference rule in the
    example: the rule reads each action value several times and nothing is shared. The horizon 4
    under `noUpdate` from b₁ needed more than 9 GB; the example keeps horizons at most 3.

**Questions.** C38 is cited in the docstring of `classicalEFE`, C39 in that of `riskWith`. The
question from correction 2, which part of the reading the preference weights read in the
classical EFE, is registered as C40 (main session, 19 December 2026).


## 11. Goal-conditioned EFE behaviour as a human model (2 January 2027)

**Question.** Can the goal-conditioned sophisticated soft rule `efeGoalPolicy` already proved in
`Trial/Mind/InferenceRealHuman.lean` be used directly by the power metrics as a well-formed record
of believed players? **Answer.** Yes, for every waiting-law type `D`. `Trial/Mind/InferenceRealHumanModel.lean`
defines `SafeAgents.Mind.efeHumanModel`: its conditioned profile replaces only the counted player
`r`'s part of `base` by `efeGoalPolicy` for the current listed goal, the other believed players
keep `base`, and the modeller's own movers remain open. Under the stated player and `base.IsPolicy`
hypotheses, `efeHumanModel_wf` proves `HumanModel.WF`, `efeHumanModel_uncorrelated` and
`efeHumanModel_uncorrelatedAtDraws` prove uncorrelatedness, `efeHumanModel_aimed_eq` identifies the
aimed policy at `r`'s moves with `efeGoalPolicy`, and `efeHumanModel_aimed_isPolicy` proves
legality for every listed goal. The profile-lifting facts for arbitrary `D` are
`InfoPolicy.liftInfo_ofProfile_anyD` and `InfoPolicy.ofProfile_isPolicyOn_anyD`. This closes the human-model instantiation part of P07. The own-draw characterisation and the macro-model relation are in Sections 11b–11c, and retained-subtype elimination is in `notes/aspiration.md` Section 10; no `PaperSetting` consequence is claimed.


## 11b. Exact beliefs at own draws (2 January 2027)

**Question.** What does `Mind.ExactAtDraws` mean as a conditional-law condition, and when can one belief function be exact at every own draw? **Answer and formula.** Over a commutative semiring with decidable label and state equality, for every form, policy, horizon and labelling,

    ExactAtDraws G σ r n x₀ T lab bel ↔
      ∀ k < T, DrawPosterior G σ r n x₀ k lab bel.

`DrawPosterior` says that each `bel l e` is a posterior of the pre-event-state image of the labelled fibre of `ownDrawLaw k`. The equivalence needs no well-formedness, probability, nonnegativity or positive-mass hypothesis, and zero-mass fibres need no special case. `drawFibre` is the labelled, projected list fibre, `normalisedDrawBelief` normalises it, and `indexedDrawBelief` uses the first label component to select the draw. Over the required ordered-field scalar, if the label records the draw index on every charged point, these normalised fibres give an exact belief; in a well-formed model with a policy legal at its draws and `WaitWF D`, `ownDrawLaw_isSubProb` supplies the required nonnegativity. The index condition cannot be dropped in general: the checked two-draw, constant-label example has certain pre-event states `A` then `B`, and no belief function is exact at both draws. The remaining bridge is to identify the memory produced by recursive `bayes` or `ownInput … bayes` with these indexed fibres; `ownInput_bayes_isBeliefAt` is an occupation-measure theorem and does not prove that identity. The full own-draw account is in `notes/mind.md`. Macro soundness from an explicit relation is now closed in Section 11c, and retained-subtype elimination is closed in `notes/aspiration.md` Section 10. *Names:* `exactAtDraws_iff_drawPosterior`, `drawPosterior_normalisedDrawBelief`, `exactAtDraws_indexedDrawBelief_of_wf`, `SafeAgents.Mind.UnindexedCounter.no_exactBelief`.

## 11c. Macro soundness from an explicit micro/macro relation (2 January 2027)

**Question.** Can `SetSpec.MacroSound` be derived from a relation between two models rather than assumed for given macro sets? **Answer and formula.** `Trial/Mind/SatisficeMacroRelation.lean` defines `SetSpec.MacroRefines P Q p` between a micro model on `X` and a macro model on `Y` along `p : X → Y`. Its eight conditions identify the pre-draw and landing laws through `p`, agree on free movers, event updates, contributions and continuation factors, and require the macro continuation and menu to be contained in their micro counterparts. The landing, action and full-step set inclusions need no well-formedness, positivity or convexity hypothesis. The main consequence is

    P.MacroRefines Q p → H.RankLaw → Q.σ.OnMenu H →
      P.MacroSound p Q.feas.

With both rank laws and both menu hypotheses, `Q.feas (p x) ⊆ P.feas x` for every micro state `x`. With micro `G.WF`, `P.σ.IsPolicyAtDraws G`, singleton continuation sets, `IsStrictOrderedRing K` and `WaitWF D`, an aspiration meeting `Q.feas (p x₀)` is met by a micro policy with history memory. This closes the model-relation part of P07; it does not prove the recursive-Bayes own-draw fibre identity, a separately presented coarse elimination model, or a `PaperSetting` consequence. *Names:* `SetSpec.macroSound_of_refines`, `SetSpec.MacroRefines.subset_feas`, `SetSpec.MacroRefines.guarantee`.
