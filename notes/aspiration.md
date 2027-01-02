# Aspiration: specification of plan tasks 2.8 and 2.16 (draft, 12 December 2026)

Written before the trial files of the two tasks (plan rule 35). Task 2.8 is extension point B:
the set-valued recursion with explicit stages, self-supporting families, and how an aspiration
crosses the events of other players (signatures only). Task 2.16 is the aspiration rule as a
decision rule with memory. The source is the aspiration paper (Dima et al. 2025,
`literature/aspirations-dima-2025/`), cited by section and equation of `MAIN.tex`; the frame is
plan Sections 4.4 (glossary), 5.11 (extension point B, test case 2), decision 13 with its
amendments, L3, L6, L12 and L13, `notes/model-design.md` Section 7.5 (ruling 35), and questions
C26 to C29 and D11 of `notes/questions.md`.

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. The
rule of the paper is one decision rule among others (ruling 10); its guarantee and the lemmas
below are statements about it. Choices of representation are working defaults, easy to reverse,
and are listed in Section 7.

Contents: 1. What the step delivers. 2. Sets of vectors. 3. The set-valued recursion and its
locality. 4. Feasibility sets and self-supporting families. 5. Memory and the aspiration.
6. Example. 7. Open points. 8. What is not in this step. 9. Result.

---

## 1. What the step delivers

Two files in the Lake library `Trial`, namespace `SafeAgents.Aspiration`. Neither changes the
core or another trial file. `SetValued.lean` imports `SafeAgents/Aspiration/Sets.lean` for the
weighted Minkowski sum `FinDist.setSum` and the operator `hullStaged`, which it generalises
(principle 5: no new operator where the existing one serves; the existing one has no state
policy, no factor and no continuation sets, see Section 3).

- `SafeAgents/Aspiration/SetValued.lean` (task 2.8): the set-valued staged recursion `setStaged`,
  its locality and defining equations; `hullStaged` as its special case; convexity and non-emptiness
  of its values; the values of state policies lie in it (soundness); self-supporting families,
  the lemma that they lie inside the feasibility sets, and the reference hulls of a finite list of
  policies as a self-supporting family; the paper's Lemma 1 and the converse of soundness as
  statements; the three kinds of propagation step (signatures and existence statements); a
  computable version on lists of generators with an example over ℚ.
- `SafeAgents/Aspiration/Rule.lean` (task 2.16): a form augmented by a memory type (`augment`); the
  aspiration rule as a policy with a memory update on it (route M); the invariant theorem (the
  value of the rule lies in the meaning of its current label); the aspiration as a function of the
  history, stored as a label with a meaning map (L6); the guarantee as a statement; the rule that
  writes memory as part of its action, on a signature whose actions carry the memory (route A,
  L3); the rule of the example.

**When a test passes** (as in `notes/power-axiomatics.md`, Section 6.5). A test passes if its
statements are written and proved against the core as it is. It fails if a statement cannot be
written, or cannot be proved, without a change of the core; a failure is a finding for the note of
Checkpoint 2. The tests are those of L12 (the set-valued operator as a stage operator), L6 (the
aspiration as a label with a meaning map) and L3 (`GameSig.withMemory`). The paper's results may
stay without proof (`sorry`, allowed in `Trial/`); they are listed in Section 9 and belong to task
9.2.

## 2. Sets of vectors

The evaluation metrics take values in a module `V` over the generic ordered field `K`
(`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`, `[AddCommGroup V] [Module K V]`); for d
metrics, `V = Fin d → K`, and `K × K` in the example. Two representations are used.

1. **Predicates, `Set V`**, with Mathlib's pointwise sum and scalar multiple (Minkowski sums) and
   `convexHull K`. They carry every statement of this step: inclusions, convexity, hulls, sums,
   intersections, and sets that are not polytopes (the satisficing bridge of plan Section 5.11).
   They cannot be evaluated: membership and inclusion are propositions, decided for a concrete set
   only by a proof. Working default for all definitions and statements.
2. **Lists of generators** (`List V`, meaning `convexHull K` of the listed points; the
   V-representation of a polytope). Minkowski sums are lists of pairwise sums, scalar multiples
   are images, the hull of a union is the concatenation; so the recursion is computable and the
   kernel evaluates it over ℚ. They represent polytopes only (no other convex set), keep redundant
   generators (lists grow with the product of the lengths), and give no membership or inclusion
   test without linear programming, which Mathlib does not provide over an ordered field
   (question C28). Used for the example only, with the statement that the meaning of the list
   recursion is the set recursion when the continuation sets are the hulls of lists.

Constraints (H-representation) are not used: Minkowski sums of them need a projection.

Convexity is the paper's standing assumption (convex polytopes, Section 3). Here it is a
property: the values of the recursion are convex when the continuation sets are, and the lemmas
that need convexity of an aspiration say so.

## 3. The set-valued recursion and its locality

**Data.** A form `G : EventGameForm S X K D`; the free movers `free : S.M → Bool` (the AI player
whose choices the sets range over); a state policy `σ` for the other movers (believed behaviour
and chance; plan L12 as amended by ruling 12); a contribution `cm : Move S X → V` and a factor
`κ : Move S X → K` for every move; a continuation set `cont : X → Set V`, read at terminal states
(ruling 16; the paper's case is `{0}`, Section 2, "It is straightforward to verify that
V(s ∈ S⊤) = {0}"). As for `Staged.linear`, the weight of a move enters through `cm` and `κ`: the
recursion with the weight `w` is the one for `w m • cm m` and `w m * κ m`.

**The three stages** (plan Section 5.11 and L12; `setStaged`), with values `Set V` at all three:

- *draw*, at a state x: `(if terminal then cont x else 0) + Σ R(x; e, y) · 𝒟(x; e, y)`, the
  weighted Minkowski sum over the draws of non-zero weight;
- *act*, at the pending move (x; e, y): if the owner of e is free, the convex hull of the union
  of `𝒬(x; e, y, a)` over the menu; otherwise `Σ σ(a | e, y) · 𝒬(x; e, y, a)` over the charged
  actions;
- *land*, at the state–action pair (x; e, y, a): `Σ L(x′) · ({cm m} + κ m · 𝒱(x′))` over the
  landing states of non-zero weight, with m the move ⟨x, e, y, a, x′⟩.

All sums run over terms of non-zero weight, since 0 · ∅ = ∅ (`FinDist.setSum`). These are the
paper's equations (4) and (5) of Section 3 with explicit stages: (4) is the land stage, (5) the
act stage of a free mover; the draw stage and the act stage of other movers are fixed-probability
sums like (4). The paper writes (5) as the union over laws p of `Σ_a p(a) 𝒬(s, a)`; for convex
non-empty `𝒬(s, a)` this is the hull of the union, the form taken here (Section 4).

**Locality.** `SetSpec.stages_local`: each stage reads its argument only where the form has non-zero
weight, given `σ.OnMenu G`. Hence the defining equation and uniqueness (`Staged.value_eq`,
`Staged.value_unique`) under the rank law alone (`feas_eq`, `feas_unique`). The value at states
is `feas`; the values at the two inner stages, `feasPend` (pending moves) and `feasAct`
(state–action pairs), are defined from it by the inner stages.

**The existing operator.** `hullStaged_eq`: `G.hullStaged free π cm` is `setStaged` with
`σ = G.lift π`, `κ = 1` and `cont = {0}`.

**Convexity and non-emptiness.** `feas_convex`: if every continuation set is convex, so is every
value. `feas_nonempty`: if every continuation set is non-empty and the menu of every charged draw
of a free mover is non-empty (a clause of `WF`), every value is non-empty.

**Observation.** The union over the free mover's actions is taken at the pending move (x; e, y),
not at the label: this is the value of an optimiser who observes the state (question D11). The
land stage reads the source x through `cm` and `κ`, so the choice may depend on x; a state policy
reads only (e, y). This is the point found in task 2.1 (f) (S5): what depends on the source is
the induced rule.

## 4. Feasibility sets and self-supporting families

**Soundness** (`linear_mem_feas`): for every state policy τ that is legal at the draws for the
free movers, the linear value (`Staged.linear`) under `σ.updateGroup free τ`, with a continuation
value in the continuation sets, lies in `feas` at every state. Proved.

**Lemma 1 and completeness** (both proved in wave 12). The paper's Lemma 1
(Section 3): the feasibility set is the convex hull of the values of the pure Markov policies.
Stated as `feas_eq_convexHull_pure`: under `G.WF`, `0 ≤ κ`, singleton continuation sets, and the
hypothesis that the pre-event state of a move determines its source (`SourceDetermined`, so that
a state policy can make every choice that the recursion makes), `feas x` is the convex hull of
the linear values at x under `σ.updateGroup free τ` for the pure τ on the menu. Without
`SourceDetermined` it fails: two sources that draw the same pending move must share the state
policy's law there, while the recursion chooses at each source (counterexample:
`HiddenCoin.feas_ne_convexHull_pure`, `Trial/Aspiration/SetValuedCounter.lean`, which also has one
for a negative factor). With history-dependent policies (Section 5) no such
hypothesis is used; that version is `feas_eq_values_hist` (proved,
`SafeAgents/Aspiration/RuleGuarantee.lean`). The paper's proof rests on Feinberg and Shwartz
(occupation measures) and on the vertices of a polytope; Carathéodory's theorem then gives d + 1
policies (plan Section 5.11).

**Self-supporting families.** A family `F` has sets `F.st x`, `F.pend x e y` and
`F.act x e y a` at the three stages. `SelfSupporting F` says that `F` lies below the stages of
`setStaged`: `F.st x ⊆ draw x F.pend`, `F.pend x e y ⊆ act x e y (F.act x e y)` at the charged
draws, and `F.act x e y a ⊆ land x e y a F.st` at the charged draws and actions of the menu. These
are the paper's conditions (6) and (7) (Section 3), with the draw stage and the other movers'
stage added and with the hull of the union in (6). `mix_subset_convexHull`: the paper's form of
(6), the union over laws on the menu of the weighted sums, lies in the hull of the union, so a
family that satisfies the paper's (6) satisfies the form here; the converse inclusion for convex
non-empty sets (`convexHull_subset_mix`) is a statement (proved since, Section 9). Results:

- `SelfSupporting.subset_feas`: a self-supporting family lies inside the feasibility sets, at all
  three stages (the plan's "lemma that a self-supporting family lies inside the feasibility
  sets"). Proved by induction on the rank, from the monotonicity of the stages.
- `refFamily R`: the reference hulls of a finite list `R` of state policies, each of the form
  `σ.updateGroup free τ` with τ legal at the draws: the convex hulls of the values of the
  linear recursion under the members of `R` at the three stages. `refFamily_selfSupporting`: for
  convex continuation sets it is self-supporting, for every finite size of `R` and with no
  assumption on dimension (the paper
  says "It is immediate", Section 3, for d + 1 policies; the nondegeneracy assumption of Section
  4.1 is not used, plan Section 5.11). Proved.

**Propagation steps, how an aspiration crosses events** (signatures; existence statements). An
aspiration is a set `ℰ ⊆ V`. There are three kinds of step, one per stage:

- `DrawSplit F x ℰ ℰ'` (crossing the draw, also when the next event belongs to another player),
  at a state that is not terminal: `ℰ' : S.E → X → Set V` with `ℰ' e y ⊆ F.pend x e y` non-empty
  at the charged draws and `Σ R · ℰ' ⊆ ℰ`;
- `ActSplit F x e y ℰ p ℰ'` (choosing, at a free mover's move; the paper's line 2 of Algorithm 1):
  a law `p` on the menu and `ℰ' a ⊆ F.act x e y a` non-empty at the charged actions with
  `Σ p(a) · ℰ' a ⊆ ℰ`; at another mover's move `p` is `σ(e, y)` (crossing the move of another
  player);
- `LandSplit F x e y a ℰ ℰ'` (the paper's line 5 of Algorithm 1): `ℰ' x′ ⊆ F.st x′` non-empty at
  the charged landing states, with `Σ L(x′) · ({cm m} + κ m · ℰ' x′) ⊆ ℰ`.

The draw and the moves of other players are fixed-probability splits like the landing; only the
free mover's move chooses probabilities. Statements `exists_drawSplit`, `exists_actSplit`,
`exists_landSplit` (proved since, Section 9): for a self-supporting family whose sets at the next
stage are convex and a non-empty aspiration inside its set at that stage, a split exists
(singletons suffice, as the paper's footnote to Section 3 notes; merging the points that belong to
the same draw, action or landing state needs the convexity of `F.pend`, `F.act` or `F.st`).
The paper's shift-and-shrink maps (Section 4) are particular splits and
are not defined here.

## 5. Memory and the aspiration

**Route M: memory as a state component with an update** (decision 13 as amended: a decision rule
is a policy with a memory update on a model augmented by a memory type; question C26, default).

- `G.augment updDraw updLand : EventGameForm S (X × Mem) K D` for a memory type `Mem`: the memory
  is written at the draw, `updDraw : Mem → X → S.E → X → Mem` (it reads the source, the event type
  and the pre-event state), and at the landing, `updLand : Mem → S.E → X → S.A → X → Mem`; the
  information maps, menus, waiting laws, waypoint flags and rank are those of the underlying state.
  The memory is not in the information states, so a rule on it is a state policy of the augmented
  form (question D11). Statements: the rank law carries over (`augment_rankLaw`), and the moves of
  the augmented form project to moves of `G` (`augment_isMove`). Proved.
- `AspRule`: a type `Λ` of labels with `mean : Λ → Set V` (L6), the free mover's law
  `pol : Λ → S.E → X → FinDist K S.A` at a pending move given the label after the draw, and the two
  updates. The memory after the draw is the aspiration of the pending move; after the landing, the
  state-aspiration of the landing state, computed from the label, the action and the landing
  state. The action-aspiration is not stored: it is a function of the label and the action, the
  merged deterministic update of plan Section 5.11 (question C26, (b) and (c)).
- `AspRule.policy free σ`: `pol` at the free movers' moves and `σ` elsewhere, a state policy of
  the augmented form; `AspRule.value`: the linear value (`Staged.linear`) on the augmented form,
  at a state with a label. Defining equation `AspRule.value_eq`. Proved.
- `AspRule.Splits` at (x, ℓ): the three inclusions of the propagation, written for the rule (draw:
  `Σ R · mean (updDraw ℓ x e y) ⊆ mean ℓ`; act and land in one: under `pol` or `σ`, the sum over
  the actions and landing states of `{cm m} + κ m · mean (updLand …)` lies in the meaning of the
  label after the draw; at terminal states the continuation value lies in `mean ℓ`).
  `AspRule.value_mem`: if a predicate on pairs (x, ℓ) implies `Splits` and is kept along every
  move of the augmented form, the value of the rule lies in `mean ℓ` wherever it holds. This is
  the correctness of the paper's Algorithm 1 ("Feasibility of aspirations is maintained as an
  invariant", Section 3), with explicit stages. Proved.
- `AspRule.ofHistory x₀ asp pol`: the aspiration as a function of the history, stored as a label:
  `Λ = List (Move S X)` (the history from x₀), the draw leaves the label unchanged, the landing
  appends the move (its source is the end state of the history). `ReadsOwnRecord free asp pol`: the
  aspiration and the law read only the free mover's record of states and own actions. Statement:
  every label reached from (x₀, []) is a history from x₀ that ends at the state
  (`ofHistory_reach`); so the reached labels are finitely many, and an index into them is an
  equivalent label. Proved.
- The guarantee (plan Section 5.11, test case 2, "Statement"): `guarantee`: if `ℰ₀`, convex or
  not, meets `feas x₀`, some state policy of the history unfolding (a policy of the free movers that
  reads the history of moves and the state, question D11) has its value at (x₀, []) in `ℰ₀`. As an
  existence statement it needs neither memory nor propagation; it is proved from
  `feas_eq_values_hist`.
  `exists_rule`: for a self-supporting family with convex sets and a non-empty
  `ℰ ⊆ F.st x₀` there is an `AspRule` with aspiration sets as labels whose value at (x₀, ℰ) lies
  in `ℰ` (proved since; weaker than intended, see the status of 25 December in Section 9).

**Route A: memory written by the action** (L3; question C26, (a)). `GameSig.withMemory S Mem mems`
pairs every action of every mover with every memory of the list `mems`. Statements:

- `withMemory_menu_length`: the menu of every move has `|menu| · |mems|` entries, so a form over
  `S.withMemory` with a charged draw of chance is well-formed only if `mems` has one element
  (`withMemory_not_wf`; `WF.chance_forced`), and the moves of other players write the memory too.
  Proved. This is a finding for L3.
- `GameSig.withMemoryFor S who Mem mems μ₀`: the variant in the trial that pairs only the actions
  of the movers in `who` with `mems` and those of the others with `μ₀`. No core change: the core's
  `GameSig` is a plain structure.
- `G.writeMem who mems μ₀ other`: the form on `X × Mem` whose landing writes the memory carried by
  the action of a mover in `who` and applies a fixed update `other` (part of the model) after the
  moves of other movers; `writeMem_rankLaw`; `MemRule`, the paper's policy `π : M × S → Δ(A × M)`
  (Section 2, "Policy") as a law on pairs at the free movers' moves; `MemRule.value` and
  `MemRule.value_eq`. Proved.

What route A shows: the memory is written before the landing, so a step that depends on the
landing state (the paper's action-to-state step, Section 4.1) is made by the next evaluation of
the policy from the written memory and the observed state; the paper memorises (s, a, ℰ_a)
(Algorithm 2, last line) for this. Across the events of other players between two decisions the
written memory does not change unless `other` records them (for example by appending the move);
otherwise the propagation must not depend on the path since the last own action.

## 6. Example

Two metrics (`V = ℚ × ℚ`), two steps. At s0 the AI player chooses l (to s1) or r (a chance move
to terminal states with contributions (1, 1) and (1, 0), probability 1/2 each); at s1 it chooses l
(contribution (1, 0)) or r (contribution (0, 1)); κ = 1, continuation {0}. Kernel-evaluated: the
generator list at s0 has the points (1, 0), (0, 1), (1, 1/2), so `feas s0` is a triangle; at s1 it
is a segment and at the terminal states a point, so the reference hulls are degenerate, as plan
Section 5.11 notes. A rule with four labels (singleton aspirations) and the laws 1/2, 1/2 at both
decisions reaches the aspiration (3/4, 1/2): its value on the augmented form is computed by the
kernel (`Ex.rule_value`), and it lies in the aspiration and in `feas s0` (`Ex.rule_value_mem`,
`Ex.rule_value_feas`).

## 7. Open points

With working defaults (taken here, easy to reverse):

1. Sets as predicates `Set V`; lists of generators only for computation (Section 2).
2. The free movers as `free : S.M → Bool`; the union taken state by state (question D11).
3. Continuation sets at terminal states as an argument (ruling 16); the paper's case `{0}`.
4. The weight of a move through `cm` and `κ`, as in `Staged.linear` (ruling 12; L12).
5. Self-supporting with the hull of the union in (6); the paper's union over laws implies it.
6. Route M updates the memory at the draw and at the landing; the action-aspiration is not stored
   (question C26, default (c) with the merged update (b)).
7. The memory is not in the information states; rules are state policies of the augmented form.
8. Route A on the variant `withMemoryFor` (Section 5).
9. The hypotheses of Lemma 1: `SourceDetermined`, `0 ≤ κ`, singleton continuation sets.

Without a working default (listed, not decided; none blocks this step):

- How an aspiration crosses events that the AI player does not observe. Route M's memory reads
  every move, which is the AI player's memory only if it observes every move;
  `notes/model-design.md` Section 7.5, item 5, leaves the case open.

## 8. What is not in this step

The shift-and-shrink and clipping maps, the directional action sets and the linear program of
Algorithm 2, the search for reference policies (Section 5), the selection criteria (Section 6),
costs (no Lean theorem on cost is planned); the interval case d = 1 and brackets (question D15);
per-coordinate discount rates (plan Section 5.11); ambiguity (no robust version); beliefs about
the present state; instructions as events of other players (question C29); infeasible
aspirations; the measurable layer; power under an aspiration rule (question C27).

## 9. Result (12 December 2026)

Both files compile with `scripts/check.sh` (the options of the build); no core change, no other
trial file changed. `Rule.lean` imports `SetValued.lean`, which imports
`SafeAgents/Aspiration/Sets.lean`. The tests:

- **L12 passes.** The set-valued operator with explicit stages, a state policy for the other
  movers, a factor per move and continuation sets is local (`SetSpec.stages_local`) and has its
  defining equation and uniqueness; `hullStaged` is its special case (`SetSpec.hullStaged_eq`).
- **L6 passes.** The aspiration is a label with a meaning map (`AspRule.mean`); with the history
  as the label (`AspRule.ofHistory`) the labels reached from the start are histories from it that
  end at the state (`ofHistory_reach`).
- **L3: a finding.** `GameSig.withMemory` gives the menu of every move `|menu| · |mems|` entries
  (`GameSig.withMemory_menu_length`), so a form over it with a charged chance draw is not
  well-formed unless `mems` has one element (`GameSig.withMemory_not_wf`), and the moves of other
  players carry memory too. The variant `GameSig.withMemoryFor` of the trial pairs only the free
  movers' actions; on it the rule that writes memory (`MemRule`) is written and has its defining
  equation (`MemRule.value_eq`), with one projection of moves (`Move.forgetMem`) and no case split
  on the action type beyond the policy. The core's `withMemory` would need the restriction to a
  set of movers to serve as L3 says; whether to change it is the main session's batch question.
  (14 December 2026: by ruling 76 `GameSig.withMemoryFor`, `withMemoryFor_menu_length` and
  `Move.forgetMem` are in the core, `SafeAgents/Core/Fin.lean`, beside `withMemory`; the finding
  and `writeMem`, `MemRule` stay in the trial; `notes/model-design.md`, Section 2.15.)

Proved: the auxiliary lemmas on weighted Minkowski sums; `value_induction` (induction on the rank
for a local staged recursion); locality, `feas_eq`, `feas_unique`, the monotonicity of the
stages, `feas_convex`, `feas_nonempty`, soundness (`linear_mem_feas`); `SelfSupporting` with
`subset_feas`, `subset_feasPend`, `subset_feasAct`; the feasibility sets are self-supporting
(`feasFamily_selfSupporting`); the reference hulls of any finite list are self-supporting
(`refFamily_selfSupporting`); `mix_subset_convexHull`; the list recursion and its meaning
(`gens_meaning`); the example (`Ex.gens_s0`, `Ex.gens_s1` by the kernel, `Ex.feas_s0`);
`augment_isMove`, `augment_rankLaw`, `AspRule.value_eq`, the invariant theorem
`AspRule.value_mem`, `ofHistory_reach`, `guarantee` (from `feas_eq_values_hist`), the statements
on `withMemory` and `withMemoryFor`, `writeMem_rankLaw`, `MemRule.value_eq`, and the example rule
(`Ex.rule_value` by the kernel, `Ex.rule_value_mem`, `Ex.rule_value_feas`).

Without proof (`sorry`, task 9.2): `convexHull_subset_mix`, `SetSpec.feas_eq_convexHull_pure`
(Lemma 1), `SetSpec.exists_drawSplit`, `SetSpec.exists_actSplit`, `SetSpec.exists_landSplit`,
`feas_eq_values_hist`, `exists_rule`.

*Status (25 December 2026).* `convexHull_subset_mix`, `SetSpec.exists_drawSplit`,
`SetSpec.exists_actSplit` and `SetSpec.exists_landSplit` are proved, statements unchanged, in
`SafeAgents/Aspiration/SetValuedSplit.lean`; the first holds without a hypothesis on the sets
(`convexHull_subset_mix_of_any`). `feas_eq_values_hist` and `guarantee` are proved in
`SafeAgents/Aspiration/RuleGuarantee.lean`, `exists_rule` in `Trial/Aspiration/RuleExists.lean`. The
last does not say what was intended: it asks only that the value of the rule lies in the aspiration,
and labels that are sets can code the histories. The intended claim, that the rule keeps its
aspirations inside the family, is `ExistsPropagatingRule`
(`SafeAgents/Aspiration/RulePropagates.lean`); it is false in general (`not_existsPropagatingRule`,
`Trial/Aspiration/RuleCounter.lean`) and holds with `SourceDetermined`
(`exists_rule_of_sourceDetermined`) or with the source stored in the label
(`exists_rule_sourceLabel`), both in `SafeAgents/Aspiration/RuleRepair.lean`. Lemma 1 is proved,
statement unchanged, in `Trial/Aspiration/SetValuedLemma1.lean`; under its hypotheses every feasible
value is also the value of a randomised state policy (`SetSpec.feas_eq_values_markov`), and neither
`SourceDetermined` nor `0 ≤ κ` can be dropped (`SetValuedCounter.lean`). So no statement of this
list is open.

*Satisficing active inference* (task 9.3, `Mind/Satisfice*.lean` in `SafeAgents/` and `Trial/`).
Where the state counts the agent's moves (`CountsMoves`), some behaviour with memory has a classical
expected free energy of at most G₀ exactly if the convex set of the totals with this value or less
meets the feasibility set at the start (`exists_histEFE_le_iff`), with no hypothesis on the
dimension or on the length of the play. A fixed number of steps is needed only for reading the
totals as probabilities; without it a risk term can be negative. Every value between two attained
ones is attained. In an example with two actions every behaviour below a threshold must
choose at random (`TwoActs.only_randomised`). *Macro aspirations*
(`Trial/Mind/SatisficeMacro.lean`): macro sets that lie, state by state, in one step of the
recursion of the micro model lie in its feasibility sets, so an aspiration that meets the macro set
of the start is met in the micro model (`MacroSound.guarantee`). The macro sets were originally given, with no macro model in the statement. *State (2 January 2027):* an explicit `SetSpec.MacroRefines` relation now derives the condition and the aspiration guarantee; see `notes/active-inference.md` Section 11c (`SetSpec.macroSound_of_refines`, `SetSpec.MacroRefines.guarantee`).

*Met in every play (26 December 2026).* The aspiration of this step is met on average. A stricter
version asks that the total of every possible play lies in the set. Some policy does this exactly if
a backward recursion works that asks each branch of chance, not only their mean, to stay inside
(`mem_sure_iff_exists_policy`), and drawing lots does not help (`mem_sure_iff_exists_pure_policy`).
It is the same as to hand every branch the old aspiration, less what the move brought
(`AspRule.allPlaysIn_iff_handed`, `mem_sure_iff_sureRule`). If a coin settles the result, the mean
can be met and this version not (`CoinOrSafe.half_mean_not_sure`;
`Trial/Aspiration/VersionsSure*.lean` **[Lean]**).

Choices to revisit (easy to reverse): the data of the recursion as one record `SetSpec`; the
value below the rank is `∅` for sets and `[]` for lists (never read under the rank law); the
draw splits are stated at states that are not terminal only; `AspRule.Splits` joins the act and
land stages, since the action-aspiration is not stored; `ownView` records the pre-event and
landing states and the free movers' actions; the labels of `exists_rule` are aspiration sets;
the update `other` of route A is a datum of the form.

Findings for the note of Checkpoint 2: the reference hulls need no nondegeneracy and the feasible
set of a state–action pair whose successors are terminal is a point (in the example the set at
`s1` is a segment); soundness needs no hypothesis on sources, while the converse for state
policies is stated with `SourceDetermined`; the guarantee follows from completeness for
history-dependent policies without using convexity; a memory written by the action cannot depend
on the landing state, so the paper's action-to-state step moves to the next evaluation of the
policy.

## 10. Set-valued elimination on retained states (2 January 2027)

**Question.** Can a rank-local recursion be solved only on retained states while preserving its original fixed point there? **Answer and formula.** Yes. For `F : X → (X → β) → β` satisfying `RankLocal rank F`, a decidable eliminated set `Z`, and any fixed point `v x = F x v`, `Trial/Aspiration/SetValuedElimination.lean` proves

    SetElim.value rank F Z bot =
      fun x : {x // x ∉ Z} => v x.1.

The construction expands each original step through eliminated successors but uses candidate values only at retained successors. The eliminated operator is rank-local, has its defining equation and has a unique solution; no probability, nonnegativity, convexity, well-formedness or bottom-value hypothesis is needed. For `RankDecreasing rank k` over the required semiring and module, expansion agrees with the existing Schur-complement construction:

    SetElim.expand rank (linStep c k) Z w x =
      elimConst rank c k Z x + (elimKernel rank k Z x).expect w,

and `SetElim.value_linStep` identifies the eliminated fixed point with `linSolve`. For feasibility sets, with the module's `Field K`, `LinearOrder K`, `AddCommGroup V` and `Module K V` assumptions, the only model-specific hypotheses are `G.RankLaw` and `P.σ.OnMenu G`, and

    P.eliminatedFeas Z bot = fun x => P.feas x.1.

**Scope.** This is elimination onto a retained subtype, not a new `EventGameForm` or `SetSpec` on a separately presented coarse state type. Iterated-elimination transitivity and the recursive-Bayes own-draw fibre identity remain open; macro soundness from an explicit model relation is instead closed in `notes/active-inference.md` Section 11c. No `PaperSetting` consequence is claimed. *Names:* `SetElim.value_eq_restrict`, `SetElim.expand_linStep`, `SetElim.value_linStep`, `SetSpec.eliminatedFeas_eq`.
