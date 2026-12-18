# Responsibility bridge: specification of plan task 2.3 (draft, 12 December 2026)

Written before the trial files of the task (plan rule 35). The frame is the plan's task 2.3 with
the paragraph added by ruling 49 (the embedding), Section 5.7 (the bullet "Responsibility"),
Section 4.3, L13, L15, L16, task 1.2, Section 8.6 and tasks 4.1 to 4.8, the questions B6, C4, C5,
C6, D6, D7 and D8, and the registers ST-16, WP-5 and CO-4. The library is the vendored copy in
`Responsibility/`. This step reads and builds its modules and never edits them. This note is phase
1 of the task and contains no Lean. Phase 2 writes the trial files once the main session has
reviewed this note.

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. The
variants 0 to 4 of Heitzig and Hiller (`RF.lean`) are candidates. The step states what holds of
them on embedded and unfolded trees and never which of them is preferred. The degrees depend on
the set of opened movers (question C5), and the statements say so where it matters.

**Evidence.** Scratch experiments outside the repository checked the types and values cited
below. They are evidence, not theorems; phase 2 turns them into theorems. They show that the
unfolding of `Trial/CoreSketch/Views.lean` compiles against the library's own types once the names
are changed. They also show that the embedding with its round trip compiles, and that the kernel
evaluates degrees on five library trees and on the toy model's view (Section 4).

Contents: 1. What the step delivers. 2. The unfolding against the library's own types. 3. The
embedding. 4. The examples and the aliases. 5. Scalars. 6. The build. 7. Open points. 8. What is
not in this step. 9. Findings.

---

## 1. What the step delivers

There are three trial files. None of them changes the core, the library or any other trial file.

- `Trial/Resp/Unfold.lean`: the unfolding of a finite model into `Responsibility.GTree` (the
  extensive-form view of L16), with its statements and the toy model's view.
- `Trial/Resp/Embed.lean`: the embedding of a tree into an event game form, the properties of the
  image, and the round trip.
- `Trial/Resp/Examples.lean`: the embedded library examples and the evaluated degrees.

The namespace is `SafeAgents.Resp`. It is a choice to revisit; any namespace other than
`SafeAgents.EventGameForm` would do. `Trial/CoreSketch/Views.lean` keeps `EventGameForm.treeView`,
`unfold`, `occLabels`, `TreeViewWF` and `TreeViewLeaves` until the main session removes them.
`Audit/Sketch.lean` imports that file, so new declarations of the same names in the same namespace
would clash. The model is passed explicitly (`treeView G opened π x₀`). Library names are always
qualified (`Responsibility.GTree`), and the namespace is never opened at file level (plan
Section 8.6; `NAMES.md` 4.2). Local `open Responsibility (GTree Path Step OwnerMap)` inside a
section is the most that is used.

**What of `Trial/CoreSketch/Views.lean` is superseded.** This step does not edit that file. Once
the trial files of this step are in the repository, two parts of it are superseded, and the main
session removes them later (`NAMES.md` 6, item 12):
- the copy `TreeTarget` (`Ix`, `Sig`, `GTree`, `countLabel`, `wfB`, `leaves`, `mkChance`,
  `mkAmbiguity`);
- the section `EventGameForm` built on it (`occLabels`, `treeSig`, `treeOwner`, `unfold`,
  `treeView`, `TreeViewWF`, `TreeViewLeaves` and the closing comment), and the section `Toy` with
  `toy_occLabels`, `toy_treeView_wfB`, `toy_treeView_leaves` and `toy_treeView_leaves_hist`.

The section `Hull` (`FinDist.setSum`, `hullStaged`, `hullStaged_local`) does not depend on the
copy, and another strand reads it. It stays.

**When a test passes** (as in `notes/power-axiomatics.md`, Section 6.5). A test passes if its
statements can be written and proved against the core and the library as they are. A test fails if
a statement cannot be written or proved without a change of the core or of the library. A failure
is a finding, together with the change that it would need. The tests of this step are those of L13
(enumerations), L15 (the evaluation route) and L16 (the view against the library's types). They
also include the two directions of the bridge (ruling 49). Every statement of this note is proved
in phase 2. Section 8 lists what belongs to Stage 4.

K is a linearly ordered field (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`) with
`[DecidableEq K]`, as in `Views.lean` (Section 5). The definitions need only `Field K` and
`DecidableEq K`.

### 1.1 Declarations of `Trial/Resp/Unfold.lean`

| Proposed name | Type, in words | Source |
|---|---|---|
| `occLabels G opened x₀` | the list of labels (e, b) of decision moves (`isDecision`) of opened players on the histories from x₀ (`histories (rank x₀) x₀`), without repetitions (`List.dedup`) | `Views.lean`, verbatim |
| `mem_occLabels` | a label is in the list iff it is the label of a decision move of an opened player on some history from x₀ | new |
| `treeSig S occ` | a `Responsibility.Sig`: labels the subtype of `occ`, `ys = occ.attach`, action shape of a label `.fin (menu length − 1)` | `Views.lean` |
| `treeOwner S occ` | a `Responsibility.OwnerMap (treeSig S occ) S.M`: the owner of the label's event type | `Views.lean` |
| `mkChance d l`, `mkAmbiguity d l` | a chance node from a list of (weight, subtree) pairs, an ambiguity node from a list of subtrees: `d` for the empty list, the subtree itself for one entry, otherwise a node with index shape `.fin (length − 1)` | `Views.lean` (in `TreeTarget`) |
| `unfold G opened π occ n h x` | for fuel n, a history h and a state x: a `GTree (treeSig S occ) (List (Move S X)) K` | `Views.lean` |
| `treeView G opened π x₀` | `unfold` with `occ = occLabels G opened x₀`, fuel `rank x₀`, the empty history and the state x₀ | `Views.lean`; L16 |
| `TreeViewWF G opened π x₀` | statement: `G.WF → π.Legal → G.NoAbsentMindedness opened x₀ → (treeView G opened π x₀).WF` | `Views.lean`; D8 |
| `TreeViewLeaves G opened π x₀` | statement: `π.OnMenu →` for every position q of the view with `q.outcome? = some h`, `G.IsHistory x₀ h` | `Views.lean`, with a weaker hypothesis |
| `TreeViewTerminal G opened π x₀` | statement: `G.WF → π.Legal →` for every such h, `G.isTerminal (endState x₀ h)` (every leaf is a whole play) | new |
| `TreeViewNoUnary G opened π x₀` | statement, without hypotheses: `(treeView G opened π x₀).NoUnary` | D7 |
| `TreeViewPosProb G opened π x₀` | statement: `G.WF → π.Legal → (treeView G opened π x₀).PosProb` (the predicate's source: question Q1) | D7 |
| `treeView_wf`, `treeView_leaves`, `treeView_terminal`, `treeView_noUnary`, `treeView_posProb` | the proofs of the five statements, for every G, opened set, π and x₀ | Section 2.3 |
| `Toy.opened`, `toy_occLabels`, `toy_treeView_wf`, `toy_treeView_leaves` | the toy model's view as in `Views.lean`, against the library's types; `toy_treeView_wf` by kernel and as an instance of `treeView_wf` (`game_wf`, `prof_legal`, `game_noAbsentMindedness`) | `Views.lean` |

`Path.outcome?` (`Responsibility/Axioms/Basic.lean`) replaces the copy's `leaves`, because the
library has no list of leaves. The statements then speak of positions, which are the library's
own objects.

### 1.2 Declarations of `Trial/Resp/Embed.lean`

T is a `Responsibility.GTree S O K` with an owner map `ag : Responsibility.OwnerMap S I`, where
`[DecidableEq I] [DecidableEq O]`.

| Proposed name | Type, in words | Source |
|---|---|---|
| `EMover I` | the movers: `player i` for each agent i, `chance`, `amb` (the ambiguity agent) | plan 5.7; CO-4 |
| `EEv Y` | the event types: `dec y` (a decision node with label y), `amb`, `chn` | new |
| `EInfo Y P` | the information states: `none` (the dummy value), `label y`, `node p` | plan 5.7 |
| `height t` | the height of a tree, 1 + the maximum over the children (0 at an outcome) | local copy (rule 28: the library's `GTree.height` sits in a 59-module closure, over ℚ only) |
| `allPos t` | the list of all positions of a tree, in depth-first order | local copy of `Path.all` (45-module closure) |
| `stepWeight s` | the weight of a step: 1 for decision and ambiguity steps, `p i` for the chance step i | new |
| `embSig T ag` | a `GameSig`: M = `EMover I`, E = `EEv S.Y`, B = `EInfo S.Y (Path T)`, A = ℕ; `kind`, `owner` and `menu` as in Section 3.2 | Section 3.2 |
| `embed T ag wp` | an `EventGameForm (embSig T ag) (Path T) K` with the duration law `WaitLaw K`, for a flag `wp : Path T → Bool` | Section 3.2 |
| `wpOutcomeChild T` | the flag true at the nodes with an outcome among their children (reading (a) of question Q2), used only to fix wp in the examples | Section 7.3, item 9 |
| `EmbedWF T ag wp`, `embed_wf` | statement and proof: `T.WF → (embed T ag wp).WF` | ruling 49 |
| `embed_noAbsentMindedness` | `T.WF → (embed T ag wp).NoAbsentMindedness (fun _ => true) .here` | D8 |
| `embed_treeShaped` | `(embed T ag wp).TreeShaped .here`, without hypotheses | B6 |
| `embed_ambiguityObservesState` | `(embed T ag wp).AmbiguityObservesState`, without hypotheses | B6 |
| `embed_instantSubmoves` | `(embed T ag wp).InstantSubmoves`, without hypotheses | C6 |
| `embed_waypointBeforeEnd_iff` | `WaypointBeforeEnd ↔` wp holds at every node that has an outcome node as a child | C6; question Q2 |
| `embed_isDecision_iff` | a draw is a decision move iff it is `(dec y, p)` at a decision node labelled y with at least two actions | Section 3.4 |
| `rtSigHom T ag` | a `Responsibility.SigHom (treeSig (embSig T ag) occ) S`, where occ is the list of occurring labels: the label `(dec y, label y)` goes to y, and the actions `Fin` go to `(S.act y).T` by position in `Ix.elems` | Section 3.4 |
| `rtSigHom_injective`, `rtOwner_compat` | the label map is injective; the owner of a round-trip label is `player (ag (ψ.f l))`, so `ag ∘ ψ.f` is the round trip's owner map into I | `RF.IsoInv`, `Relabel` |
| `histOutcome T h` | the outcome at the end of a history: `(endState .here h).outcome?`, an `Option O` | Section 3.4 |
| `liftEv T ε` | the undesired outcome set on histories: `histOutcome T h = some o` with `ε o` | Section 4 |
| `Renaming ψ g U V` | the relation "V is U with labels renamed along ψ, actions along ψ.e, outcomes along g, and the successors of every ambiguity and chance node re-indexed along a bijection" (an inductive type, like `TIso`) | Section 3.4; finding 3 |
| `Renaming.toChain` | a renaming decomposes: `(U.mapO g).relabel ψ` reaches V by finitely many single steps `Ctx (SigHom.id S) Reindex` | links to the library's (Relabel), (OCon), (Reindex) |
| `Renaming.noUnary_iff`, `Renaming.posProb_iff` | a renaming preserves `NoUnary` and `PosProb` in both directions | Section 3.5 |
| `roundTrip_renaming` | `T.WF → T.PosProb → T.NoUnary →` for every profile π: `Renaming (rtSigHom T ag) (histOutcome T) (treeView (embed T ag wp) (fun _ => true) π .here) (T.mapO some)` | ruling 49; D7 |
| `roundTrip_needs` | `T.WF → π.Legal →` if the round trip is a renaming of `T.mapO some`, then `T.PosProb ∧ T.NoUnary` | Section 3.5 |
| `treeView_embed_wp` | the round trip does not depend on wp (by `rfl`) | Section 3.3 |

### 1.3 Declarations of `Trial/Resp/Examples.lean`

| Proposed name | Content | Source |
|---|---|---|
| `Throw.rt_wf`, `Throw.rt_renaming` | the rock-throwing tree of `Examples/Fig1.lean` (`Throw.TK`, generic K): the round trip is well formed and a renaming of the tree (instances of Section 3) | ruling 49 |
| `Throw.rt_Rb_odquws_i`, `Throw.rt_Rb_odquws_ij`, `Throw.rt_Rb_clbodm_j` | over ℚ, by kernel: at all positions, the backward degrees on the round trip equal those on the tree (list equality along `allPos`) for variant 3 (`Rb_odquws` with `ownerInfo`) and the groups {i} and {i, j}, and for variant 0 (`Rb_clbodm`) and the group {j} | L15; C4 |
| `Throw.rt_Rb_odquws_v6_ij` | at the image of the library's position `v6`, variant 3 backward for {i, j} is 2, the value of `Throw.Rb_odquws_v6_ij` | L15 |
| `Shoot.rt_…` | the same for the tree `Shoot` of `Fig1.lean` (an ambiguity root, one information set across its branches): variant 3 backward and forward, variant 1 backward | B6 |
| `Climate.rt_…` | the same for `Climate` (`Examples/Climate.lean`): variant 3 backward, variant 2 forward | B6 |
| `MinProb.rt_…` | `MinProb.T (1/4) (3/4)` (`Examples/Fig1cd.lean`, chance nodes): well formed, degrees of variant 3 agree | D7 |
| `MinProb.rt_size_zero`, `DmuNeg.rt_size` | the failures: the round trip of `MinProb.T 0 1` has 3 positions against 7, that of `DmuNeg.T` (`Examples/Counterexamples.lean`) 7 against 11 | D7; Section 3.5 |
| `Toy.Rf_odquws_h`, `Toy.Rf_odquws_r`, `Toy.Rf_odquws_h_closed` | on the toy model's view from `s0`, with the play ending in `lose` as the undesired outcome set: variant 3 forward at the root is 1/6 for {h} and for {r} with both opened, and 0 for {h} with only h opened (the robot closed by its policy) | L13, L15; C5 |
| aliases | Section 4.3 | plan 8.6, rule 25 |

---

## 2. The unfolding against the library's own types

### 2.1 What changes from `treeView`

The definitions of `Views.lean` carry over unchanged in substance. The scratch port compiled after
the names alone were changed. What changes:

- **Target types.** `TreeTarget.Sig` and `TreeTarget.GTree` become `Responsibility.Sig` and
  `Responsibility.GTree`. The library's `Sig` has the copy's fields (`Y` with its decidable
  equality, `ys`, `mem_ys`, `act`), and `GTree` has the copy's four constructors.
- **The signature.** The labels are the subtype `{l : S.Label // l ∈ occ}` of the pairs
  (event type, owner's information state), with `ys = occ.attach`. Decidable equality comes from
  the instances of `GameSig`. No enumeration of E or B is needed (L16; question D6).
- **The action shapes.** A label l has the shape `.fin (len − 1)`, where len is the length of its
  menu (task 1.2: the menu is a function of the label, in a fixed order). So its actions are
  `Fin len` (`Ix.fin n` denotes `Fin (n + 1)`), and action i is entry i of the menu. A decision
  move has len ≥ 2, so the subtraction loses nothing. The successors of chance and ambiguity
  nodes have the shape `.fin (k − 1)` for k ≥ 2 successors (`mkChance`, `mkAmbiguity`).
- **The label count.** The library defines `countLabel y t` as the length of
  `positionsWithLabel y t`, while the copy recursed directly. The proof needs the count of a node
  as its own contribution plus the sum over its children. The library proves this in
  `Results/TIsoBase.lean` (21 modules). The trial re-proves it locally from `positionsWithLabel`
  (rule 28; the reason is import cost).
- **Leaves.** The copy's `leaves` is replaced by positions with `Path.outcome?`.
- **The model as an explicit argument**, in the namespace `SafeAgents.Resp` (Section 1).

The outcomes stay the histories `List (Move S X)`, so an undesired outcome set can read actions.
The case split of a move is unchanged. A chance node goes over the supported draws (e, y); then
comes a decision node (an opened player at a decision move), an ambiguity node (the ambiguity
agent, whatever the opened set), a chance node over the policy (a closed player), or nothing
(chance, and forced moves). Last comes a chance node over the supported landing states. The fuel
is `rank x₀`.

### 2.2 The statements

- `TreeViewWF`: under `G.WF`, `π.Legal` and `G.NoAbsentMindedness opened x₀` (the label
  condition, question D8), the view satisfies `GTree.WF`. Perfect recall is not needed. The order
  must fit the field (`IsStrictOrderedRing`); with an arbitrary `LinearOrder` on ℚ the statement
  is false (the Stage 0 check recorded in `Views.lean`).
- `TreeViewLeaves`: under `π.OnMenu` alone, every outcome of the view is a history from x₀.
  `Views.lean` assumed `G.WF` and `π.Legal`; only `OnMenu` is used, since `IsMove` asks that the
  draw and the landing be charged and that the action be on the menu, and a closed player's action
  comes from the support of its policy.
- `TreeViewTerminal` (new): under `G.WF` and `π.Legal` every outcome h of the view is a whole play,
  `G.isTerminal (endState x₀ h)`. The round trip uses it: the outcome of an embedded tree is read
  at the end of the history (Section 3.4).
- `TreeViewNoUnary` holds without hypotheses. `mkChance` and `mkAmbiguity` make a node only from
  two or more entries, and a decision node arises only at a decision move (`isDecision`: menu
  length at least 2).
- `TreeViewPosProb` holds under `G.WF` and `π.Legal`. `FinDist.normal` lists each point of the
  support once with its total weight, and that weight is positive when the listed weights are
  non-negative. Without non-negativity a total weight can be 0 (entries that cancel), so the
  hypotheses are needed.

With the last two the view follows the library's conventions, as the default of question D7 asks.
It lists successors of positive weight only, and it contracts nodes with a single successor:
forced moves of opened players, closed players with a pure policy, chance moves (whose randomness
is in the landing), and draws or landings with one supported point.

### 2.3 Proof plan

All five proofs go by induction on the fuel, generalised over the history h and the state x, with
the invariant that h is a history from x₀ ending at x (`G.IsHistory x₀ h`, `endState x₀ h = x`).

1. **Local lemmas on `normal`** (the core is frozen, so they sit in the trial file). An entry
   (a, w) of `d.normal` has `d.Charges a` and w = `d.weight a`. The points of `d.normal` are
   distinct. The weights of `d.normal` sum to `d.mass`. Under `d.NonNeg` they are positive, being
   sums of non-negative weights of which one is not zero. The basis is
   `FinDist.toFinsupp_normal`.
2. **Chance part of `TreeViewWF`, and `TreeViewPosProb`.** A chance node comes from `mkChance`
   over `d.normal.entries` with d among `G.pre x`, `G.land e y a` and `π e b`. Its weights are
   non-negative by `pre_nonneg`, `land_prob` and `Legal.prob`, and they sum to `d.mass`, which
   equals one: for d = `G.pre x` by `pre_mass`, since a terminal state gives a leaf; for the
   landing by `land_prob`; for the policy by `Legal.prob`, since the menu of a charged draw is not
   empty (`menu_ok`).
3. **Label part of `TreeViewWF`.** Every decision node of `unfold … n h x` carries the label of a
   decision move of an opened player at the end of some history h ++ h′ from x₀. If a node with
   label l had a descendant with label l, both labels would occur on one history from x₀. That
   contradicts `NoAbsentMindedness opened x₀`, under which the decision labels along every
   history have no repetitions. The count decomposition of Section 2.1 turns this into
   `countLabel l (child a) = 0`.
4. **`TreeViewLeaves`.** Each appended move ⟨x, e, y, a, x′⟩ satisfies `IsMove`. Its draw and
   landing come from supports of `normal`, and its action from the menu (decision nodes, `take 1`
   for chance and forced moves) or from the policy's support (`OnMenu`).
5. **`TreeViewTerminal`.** Add `rank x ≤ n` to the invariant. A leaf arises at fuel 0, where the
   rank is 0 and no move is possible, or where a list of successors is empty. Under `G.WF` and
   `π.Legal` both cases force `isTerminal`: a non-terminal state has a charged draw (mass 1), a
   non-empty menu and a landing of mass 1. The remaining cases (an index outside the menu, a label
   outside `occ`) cannot occur, by `mem_occLabels` and the length of the action type.
6. **`TreeViewNoUnary`.** Structural, as said above.

`mem_occLabels` follows from `mem_histories` in the core and `List.mem_dedup`.

---

## 3. The embedding of a `GTree` into an event game form

### 3.1 States: nodes as histories

A node is named by its path from the root, the library's position `Responsibility.Path T`: the
list of steps (`.dec a`, `.amb i`, `.chn i`) from the root. The states are `Path T`, the start
state is `.here`, and the state of a node is its history from the root (plan 5.7: "X is the set of
histories"). The derived `DecidableEq (Path T)` needs `DecidableEq O` and `DecidableEq K`, so both
are hypotheses of the embedding. Positions are finite in number. The local `allPos` lists them,
but the embedding itself needs no enumeration of states.

### 3.2 The data

| Component | Definition | Source |
|---|---|---|
| movers M | `EMover I`: `player i` for each agent i of the owner map, `chance`, `amb`; `kind` player, chance, ambiguity | plan 5.7; CO-4 |
| event types E | `EEv S.Y`: `dec y`, `amb`, `chn`; owner `player (ag y)`, `amb`, `chance` | new |
| information states B | `EInfo S.Y (Path T)`. Player j at a decision node labelled y with `ag y = j`: `label y`. The ambiguity agent: `node p`, its position, everywhere. Every other case: `none`, the dummy value | plan 5.7 ("a dummy value where i does not move") |
| actions A | ℕ | choice to revisit |
| menu | `dec y` and any b: `range n`, n the number of actions of y; `amb` at `node p`: `range k`, k the number of children of p; `amb` elsewhere: `[]`; `chn`: `[0]` | task 1.2 (the menu is a function of the label) |
| `pre p` | at an outcome node: empty (terminal); at a decision node labelled y: the point mass at `(dec y, p)`; at an ambiguity node: at `(amb, p)`; at a chance node: at `(chn, p)` | one move per node |
| `land e p k` | `dec y` or `amb` with action k: the point mass at child k (entry k of `Step.all`); `chn`: the children with the chance probabilities (`stepWeight`) | — |
| `hold` | `WaitLaw.none` for every move (no wait) | choice to revisit: responsibility uses no time |
| `wp e p` | `wp p` for a given `wp : Path T → Bool` | question C6; question Q2 |
| `rank p` | `height p.subtree` | rank law |

A chance node becomes a move of the chance mover whose landing kernel carries the probabilities,
because chance has a single action in the core (`chance_forced`; CO-4). An ambiguity node becomes
a move of the ambiguity agent with one action per child. A decision node becomes a move of its
agent at the information state `label y`, so the label of the move is `(dec y, label y)`, and two
nodes share a label iff they share an information set.

**Ambiguity (question B6).** The ambiguity agent observes the node (`node p`). The image is
therefore tree-shaped and satisfies `AmbiguityObservesState`, and under these two predicates a
resolution per state is the same as one per history (the core's comment on `TreeShaped`). The
library's resolution per node and the core's resolution per true state agree on every embedded
tree. The alternative of register CO-4 for hidden information (a decision node of a fictitious
agent) does not arise in this direction, because a tree's ambiguity nodes are explicit.

**Duration law.** The simplest law, no wait, is used for every move. Responsibility reads no time.
A law that also models durations, such as `TimeInState` with a clock in the state, is a choice
to revisit and is not stated.

### 3.3 Statements on the image

- `embed_wf`: `T.WF → (embed T ag wp).WF`. Of `T.WF` only the chance part is used. The menus are
  non-empty because every index shape has an element (`Ix.elems_ne_nil`, `Tree.lean`), they have
  no repetitions (`range`), chance has the menu `[0]`, every landing is a probability (a point
  mass, or the chance probabilities, which sum to 1), a child is lower than its parent, and
  `WaitLaw.none` is well formed.
- `embed_noAbsentMindedness`: `T.WF → NoAbsentMindedness (fun _ => true) .here`. The decision
  labels along a history from the root are the labels `(dec y, label y)` of its decision nodes
  with at least two actions, and the clause "no label below itself" of `T.WF` makes them distinct.
  Perfect recall is not stated; the library's trees need not have it.
- `embed_treeShaped` and `embed_ambiguityObservesState`, without hypotheses (Section 3.2).
- `embed_instantSubmoves`, without hypotheses. Every move waits for nothing, and every draw from a
  node has that node as its pre-event state, whatever wp is.
- `embed_waypointBeforeEnd_iff`: `WaypointBeforeEnd` holds iff wp is true at every node with an
  outcome node among its children (question Q2).
- `treeView_embed_wp`: the unfolding never reads wp, so the round trip does not depend on it
  (`rfl`). No statement or example of this step depends on the answer to question Q2.

### 3.4 The round trip: unfold ∘ embed

U := `treeView (embed T ag wp) (fun _ => true) π .here`: every agent is opened, so no player is
closed and the profile π is never read. The occurring labels are the pairs `(dec y, label y)` for
the labels y of decision nodes of T with at least two actions.

- **The renaming map** `rtSigHom T ag : SigHom (treeSig (embSig T ag) occ) S`. Its label map
  sends `(dec y, label y)` to y. The cases `amb` and `chn` cannot occur, by `mem_occLabels`, so
  the map is total without a default label. Its action bijections send `Fin n` to `(S.act y).T`
  by position in `Ix.elems`. This needs `Ix.elems_nodup` (`Results/Prop2.lean`, 20 modules),
  which is re-proved locally. The label map is injective but not surjective: labels of S that
  do not occur in T, or occur only with one action, have no preimage. So the renaming runs from
  the round trip into the original. A map S → (labels of U) does not exist in general.
- **The relation** `Renaming ψ g U V` renames labels along ψ.f, actions along ψ.e and outcomes
  along g, and re-indexes the successors of every ambiguity and chance node along a bijection,
  with the chance probabilities transported. The library has no such relation (finding 3).
  `TIso` keeps the index shapes. `Ctx φ Reindex` re-indexes at positions that are not nested
  (below its `here` nothing changes), and it needs φ = `SigHom.id`, because `Reindex` keeps the
  signature. `Renaming.toChain` therefore decomposes a renaming into the library's terms: from
  `(U.mapO g).relabel ψ`, finitely many single steps `Ctx (SigHom.id S) Reindex` reach V. This is
  the form in which (Relabel), (OCon) and (Reindex) of `Axioms/Axioms.lean` apply.
- **Outcomes.** An outcome of U is a history h. `histOutcome T h` is the outcome of the node at
  its end (`Path.outcome?`, an `Option O`), and the original is compared as `T.mapO some`.
- **`roundTrip_renaming`.** Under `T.WF`, `T.PosProb` and `T.NoUnary`, for every π:
  `Renaming (rtSigHom T ag) (histOutcome T) U (T.mapO some)`. Proof plan: induction on the tree
  at a node p, with fuel at least `height p.subtree` and the history of p. The draw at p is a
  point mass, so `mkChance` contracts it. A decision node has at least two actions (`NoUnary`),
  so it is a decision move and becomes a decision node, whose child i is the landing at child i,
  again contracted. An ambiguity node becomes an ambiguity node with the same children, in the
  order of `Step.all`. A chance node is a forced move (contracted) followed by the landing
  kernel. By `PosProb` every child is in its support, and by `NoUnary` there are at least two,
  so it becomes a chance node with the same probabilities. An outcome node is terminal and gives
  the leaf h with `histOutcome T h = some o`.
- **Owners.** `rtOwner_compat`: the owner of a label l of U is `player (ag (ψ.f l))`. With the
  agents read back as I, this is the hypothesis `ag' (φ.f y) = ag y` of `RF.IsoInv`.
- **Degrees.** The step does not prove a general transfer of degrees. That needs (Reindex) along
  the chain together with (Relabel) and (OCon) for each variant. These sit in `Prop2` (20
  modules) and in `Results/TreeIso.lean`, `RelabelInv.lean` and `OCon.lean` (61 to 62 modules).
  The transfer belongs to Stage 4 (task 4.2). The step checks it on examples by kernel
  (Section 4).

### 3.5 What fails without `PosProb` and `NoUnary`

U always satisfies `NoUnary` (`treeView_noUnary`) and, for legal π, `PosProb`
(`treeView_posProb` with `embed_wf`). A renaming preserves both in both directions, and so does
`mapO`. Hence `roundTrip_needs`: under `T.WF` and `π.Legal`, if U is a renaming of `T.mapO some`,
then T satisfies `PosProb` and `NoUnary`. Without them the round trip is a smaller tree. A branch
of probability zero is dropped, because `normal` lists the support only, and a node with a single
successor is contracted. The examples of Section 4 measure this. Of `MinProb.T 0 1` 3 of 7
positions remain; of `DmuNeg.T` 7 of 11 remain.

What then happens to the degrees is a property of each measure, which the library already proves
for the single rewrites. (IST), the contraction of a node with one successor, holds for variants
0 to 4 (`clbodm_IST`, `lbods_IST`, `quwods_IST`, `odquws_IST`, `odquwns_IST`; `Prop2`). (IZP),
the removal of a branch of probability zero, holds for variant 1 (`lbods_IZP`). Its restriction
(IZP′), with no information set straddling the removed branch, holds for variants 2 to 4
(`quwods_IZP'`, `odquws_IZP'`, `odquwns_IZP'`; `Prop2`). Variant 0 satisfies neither
(`clbodm_not_IZP_K`, `clbodm_not_IZP'_K`, `Results/LiftK.lean`), and variant 2 fails (IZP)
(`quwods_not_IZP_K`). A round trip without the hypotheses of question D7, as a chain of these
rewrites, is not in this step (Section 8).

### 3.6 Remark: embed ∘ unfold

For a model G, embedding the view `treeView G opened π x₀` and unfolding again gives the view back
up to renaming. This is `roundTrip_renaming` applied to the view, whose hypotheses are
`treeView_wf`, `treeView_posProb` and `treeView_noUnary`. The model itself is not recovered. Its
states, event types, durations, waypoint flags, the closed movers' policies and the nodes that the
view contracts are lost, and two models with the same view embed alike. This direction is a
remark only and has no declaration in this step.

---

## 4. The examples and the aliases

### 4.1 Which trees, which degree

| Tree (library file) | What it tests | Evaluated over ℚ, at all positions | Evidence |
|---|---|---|---|
| `Throw` (`Fig1.lean`) | two agents, decision nodes only; the rock-throwing example of plan task 4.4 | variant 3 backward for {i} and {i, j}; variant 0 backward for {j}; at the image of `v6`, variant 3 backward for {i, j} is 2 (`Throw.Rb_odquws_v6_ij`) | agrees; 7 positions in both |
| `Shoot` (`Fig1.lean`) | an ambiguity root, one information set across its branches (B6) | variant 3 backward and forward; variant 1 backward | agrees; 7 positions in both |
| `Climate` (`Climate.lean`) | an ambiguity root with an information set across the branches, 13 outcomes | variant 3 backward; variant 2 forward | agrees |
| `MinProb.T (1/4) (3/4)` (`Fig1cd.lean`) | chance nodes | variant 3 backward | agrees |
| `MinProb.T 0 1` (`Fig1cd.lean`) | a branch of probability zero (D7) | positions only | 3 against 7 |
| `DmuNeg.T` (`Counterexamples.lean`) | unary decision and chance nodes (D7) | positions; variant 3 backward for {i, j} at the four outcomes | 7 against 11; the four values are 1 in both, as (IST) for variant 3 predicts |
| the toy model's view from `s0` (`SafeAgents/Examples/Toy.lean`) | the unfolding direction (L13, L15) and the opened set (C5) | variant 3 forward at the root, undesired outcome set "the play ends in `lose`": 1/6 for {h} and for {r} with h and r opened; 0 for {h} with only h opened | as stated |

The measure is variant 3 of Heitzig and Hiller (`Rb_odquws`, `Rf_odquws`) with the library's
group-information model `ownerInfo` (task 4.7, default). That follows the default of question C4,
one variant of `RF.lean`. The comparisons with variants 0, 1 and 2 cost nothing extra and are kept,
and each claim names its measure. On a round trip the owner map is `ag ∘ (rtSigHom T ag).f` (the
agents read back as I) and the undesired outcome set is `liftEv T ε`. Positions are compared by
list equality along `allPos`, which lists both trees in the same order, because the round trip
keeps the order of children. One pointwise statement per tree names the library's own theorem
(`Throw.Rb_odquws_v6_ij`; for `Climate`, `Climate.Rb_odquws_v10`). The proofs are `decide
+kernel`, as in the library's examples. Each scratch file checked in 6 to 10 seconds.

`Examples/Hook.lean` is not embedded. It imports `Results/WeightedAgree.lean`, whose closure has
93 modules and contains the main measure, so it is not reachable without that measure.

The structural statements (well-formedness, `roundTrip_renaming`) of `Throw`, `Shoot`, `Climate`
and `MinProb` hold for every field, since the library defines these trees for a generic K
(`Throw.TK`, `Climate.T`). In phase 2 they follow from the general theorems, and the kernel
checks their ℚ instances.

### 4.2 L13 and L15

- **L13 (enumerations; question D6).** The view enumerates its labels by the occurring labels
  (`occ.attach`), so the toy model's enumerations of E and B are not used. The library's `Ix`
  shapes give the actions and successors. The kernel evaluates the toy view and its degrees. No
  `Fintype`-based bijection occurs, so the point that D6 leaves untested (whether such bijections
  block kernel evaluation) is not touched.
- **L15 (the evaluation route).** Degrees on unfolded and embedded trees are computed by the
  kernel over ℚ, through the library's own functions, unchanged.

### 4.3 Aliases

These are proposals. Phase 2 checks how the pretty-printer and the declaration browser show each
one before it is used (`NAMES.md` 4.2, item 3), and the main session enters them in `NAMES.md`.
Each is an `abbrev`, so that the library's lemmas apply unchanged, and each sits on the framework
side (plan Section 8.6). The library's names are not renamed.

| Alias | Library name | Framework word (`NAMES.md` 5.2) |
|---|---|---|
| `Resp.PureProfile S` | `Responsibility.Profile S` | pure profile (distinct from `SafeAgents.Profile`) |
| `Resp.Position T` | `Responsibility.Path T` | position |
| `Resp.TreeStep t` | `Responsibility.Step t` | step of a tree |
| `Resp.UndesiredSet O` | `Responsibility.Event O` | undesired outcome set |
| `Resp.ResolutionPerNode T` | `Responsibility.Res T` | resolution per node |

The measures get no alias. In text they are "variant k of Heitzig and Hiller", and in Lean their
library names (`NAMES.md` 5.2). If the check shows an alias badly, it is dropped and the qualified
name is used.

---

## 5. Scalars

- The definitions are over a generic K with `[Field K] [DecidableEq K]`. `FinDist.normal` and the
  derived equality of positions need `DecidableEq K`. The statements add `[LinearOrder K]
  [IsStrictOrderedRing K]`, as the library's variants 0 to 4 do. With an arbitrary order the
  statement `TreeViewWF` is false (Section 2.2).
- ℚ is used only for kernel computations: the degrees of Section 4 and the toy model, whose game
  form is defined over ℚ (`Toy.game`). No statement of the step is about ℚ alone. The structural
  statements on the library's trees are over K (Section 4.1). A lift of the toy values to K (as
  `Toy.gac_s0_K` does for capabilities) needs a change of scalars of the model and the library's
  `GTree.mapP` with `RF.IsCast`. It is not in this step.
- No real numbers occur.

---

## 6. The build

**Imports.**
- `Unfold.lean`: `SafeAgents.Examples.Toy` (which brings `SafeAgents.Core.Fin`) and
  `Responsibility.Results.Convention` (`GTree.NoUnary`). Its closure has 11 library modules:
  `Tree`, `ListMinMax`, `Likelihood`, `InfoModel`, `Values`, `RF`, `Transform/Ctx`,
  `Transform/Local`, `Axioms/Basic`, `Axioms/Axioms` and `Results/Convention`. The import for
  `GTree.PosProb` depends on question Q1.
- `Embed.lean`: `Trial.Resp.Unfold` only. `SigHom`, `relabel`, `mapO`, `Ctx`, `Reindex` and
  `Path.outcome?` are in that closure.
- `Examples.lean`: `Trial.Resp.Embed`, `Responsibility.Examples.Fig1`, `Fig1cd`,
  `Counterexamples` and `Climate`, each of which imports only `RF`.

**Cost.** 15 library modules, about 3,000 lines. All of them built in this step under the shared
lock with `LEAN_NUM_THREADS=2`. `Responsibility.RF` with its five predecessors took 39 s of wall
time. The other nine took 82 s: `Climate` 74 s, `Counterexamples` 8.4 s, `Fig1` 7.0 s, the other
six 4 to 5.5 s each. They are built once and cached afterwards. Without `Climate` the cost is under
a minute. Option (a) of question Q1 would add `Results/PContPos.lean`, whose closure has 78 modules
and about 31,000 lines. It was not built in this step, because it would hold the shared lock for
long and approach the size of the whole library. The imported modules contain no `sorry`, no
`native_decide` and no axiom (checked by search).

**Changes to the build (made by the main session).**
- `lakefile.toml`: none. The glob `Trial.+` covers `Trial/Resp/`, and `lake build Trial` builds
  the imported library modules as dependencies. The library keeps its own options
  (`autoImplicit` true), and the trial files keep `autoImplicit` false.
- `scripts/gate.sh`: none.
- `Audit/Sketch.lean`: add `import Trial.Resp.Unfold`, `Trial.Resp.Embed` and
  `Trial.Resp.Examples` once they are free of `sorry`. The audit selects declarations by the
  module root `Trial`, so the library's declarations are not audited there; their audit is
  `AuditResponsibility`, which this step does not build.
- `scripts/check_sources.py` has no rule against trial files importing `Responsibility.*`.
- Per-file checks (`scripts/check.sh`) need the imported library modules built first
  (`lake build Responsibility.Results.Convention …`), because `lake env lean` builds nothing.
- The rows of `Trial/README.md` and the entries of `NAMES.md` (the names of Section 1, the
  aliases, the removal of `TreeTarget`). `NAMES.md` 5.3 plans a Lake library of its own for files
  that import `Responsibility.*`. The trial library already lies outside the default build, so
  this step needs none. The new library is a point for Stage 4.

---

## 7. Open points

### 7.1 Open points with a working default (the step uses the default)

| Point | Working default, and how this step uses it | Source |
|---|---|---|
| Resolution of ambiguity per state or per history | per true state in the core, per history in the view; on embedded trees the two agree (`embed_treeShaped`, `embed_ambiguityObservesState`) | question B6 |
| Which measure is applied first | one variant of `RF.lean`: variant 3 is evaluated, variants 0, 1 and 2 are compared, and every claim names its measure | question C4; register WP-5 |
| Opened movers | an input of the view; the round trip opens every agent; the toy model's degree changes with the opened set (1/6 against 0) | question C5 |
| Waypoint flags of an embedded tree | "the moves that land in an outcome node"; the embedding cannot express this as worded, so wp is an argument and no statement depends on it (question Q2) | question C6; register ST-16 |
| Enumerations, universe | explicit enumerations and carriers in `Type`; the view needs no enumeration of labels; kernel evaluation over ℚ | question D6 |
| The canonical tree | follow `PosProb` and `NoUnary`: the view proves both, and the round trip assumes both | question D7 |
| Recall | the label condition is a hypothesis of the view; perfect recall is neither assumed nor stated | question D8 |
| Roles | an ambiguity node is a move of the ambiguity agent with full information; chance has one action | register CO-4 |
| Group-information model | `ownerInfo` | plan task 4.7 |

### 7.2 Questions without a working default (rule 36)

Neither question blocks phase 2. Question Q1 affects three statements, which phase 2 writes last.

- **Q1. Where `GTree.PosProb` comes from.** `NAMES.md` 5.2 lists the predicate as existing in
  the library, and it is there, but in `Results/PContPos.lean`, whose closure has 78 modules and
  about 31,000 lines (`GTree.NoUnary` is in `Results/Convention.lean`, 11 modules). It enters
  `TreeViewPosProb`, `roundTrip_renaming` and `roundTrip_needs`. Options:
  (a) import `Results/PContPos.lean` (78 modules, not built so far);
  (b) a structural copy of `posB` and `PosProb` (about 10 lines) in the trial, with import cost
  as the reason under rule 28, and the statement that the copy agrees with the library's
  predicate left to the first file that imports the library's module;
  (c) the main session moves `posB` and `PosProb` into a small library module. That edits the
  library, whose copy is never edited by hand (plan Section 8.6, rule 26), and it moves cited
  lines.
- **Q2. Which reading of the default of question C6.** The flag `wp : E → X → Bool` reads the
  event type and the pre-event state, so it cannot see where a move lands. In the embedding it is
  a function of the node. Readings: (a) wp at the nodes with some outcome among their children;
  (b) at the nodes all of whose children are outcomes; (c) a closing forced move inserted before
  every outcome node and flagged alone (the embedding gains states); (d) every move, so each node
  is an event (the finest model). They differ only in trees that mix outcome and other children
  at one node (`Hesitation` of `Counterexamples.lean` does; `Throw`, `Shoot` and `Climate` do
  not). `WaypointBeforeEnd` holds under (a), (c) and (d), and fails under (b) for such trees. With
  a flag per node, no reading makes a whole tree one event when such a node exists, so the
  default's reason ("a whole embedded tree is one event") holds only under (c) or for trees
  without such nodes. The step takes wp as an argument (`embed_waypointBeforeEnd_iff`,
  `treeView_embed_wp`). The examples need some wp to compute and fix reading (a) (Section 7.3,
  item 9). Nothing depends on the choice. The answer matters for task 4.4.

### 7.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The namespace `SafeAgents.Resp`. The model is an explicit argument.
2. Statements as `def … : Prop` with separate theorems, as in `Views.lean`.
3. `TreeViewLeaves` with the weaker hypothesis `π.OnMenu`, and the new `TreeViewTerminal`.
4. The states of the embedding are positions `Path T`, not numbered nodes.
5. The movers `EMover I` (including agents of I that own no label), the event types `EEv` and the
   information states `EInfo` with the dummy value `none`.
6. Actions in ℕ with menus `range n`, not the tree's own action types.
7. A chance node as a forced chance move whose landing kernel carries the probabilities.
8. `pre` as the point mass at (event type, node): one move per node, with the node as its own
   pre-event state.
9. wp as an argument; the examples fix reading (a) of question Q2 (`wpOutcomeChild`).
10. The duration law `WaitLaw.none` for every move.
11. The rank is the height of the subtree.
12. The round trip opens every agent and holds for every profile.
13. The relation `Renaming` of the trial, from the round trip into the original. Outcomes are
    compared through `Option O` (`histOutcome`, `T.mapO some`).
14. `rtSigHom`: the label map with the impossible cases discharged by `mem_occLabels`, and the
    actions by position in `Ix.elems`. The owner map of the round trip is `ag ∘ (rtSigHom T ag).f`.
15. Variant 3 with `ownerInfo` as the evaluated degree, compared at all positions by list
    equality along `allPos`.
16. `liftEv`: the undesired outcome set on histories, read at the end node.
17. Local copies of `height`, `Path.all` (`allPos`), `Ix.elems_nodup` and the decomposition of
    `countLabel`, in place of imports of 20 to 59 modules. Rule 28 asks for a reason in the
    decisions register (the main session records it). The alternative is to import the modules.
18. `Climate` among the examples, despite its 74 s build (Section 6).

---

## 8. What is not in this step

Stage 4, tasks 4.1 to 4.8:
- **Task 4.1.** The correctness of the view: for every pure profile of the opened movers, the
  tree's likelihood (`like`) of every outcome set and its probabilities of reaching each node
  equal those of the closed model from x₀ (with `prefixMass` and `PrefixWeightAgrees`, L14). Also
  a view that starts with an initial chance or ambiguity move instead of x₀, and a round trip
  without the hypotheses of question D7, as a chain of the rewrites (IST) and (IZP).
- **Task 4.2.** The library's theorems applied to unfolded and embedded models. This includes
  the general transfer of degrees along `Renaming.toChain` (with (Reindex), (Relabel) and (OCon)
  per variant) and lifting the toy model's values to K.
- **Task 4.3.** The recall predicates: the form at all histories, perfect group recall
  (`GTree.PerfectGroupRecall`) derived from the information maps.
- **Task 4.4.** Invariance of the waypoint chain under reordering hidden sub-moves, where the
  answer to question Q2 matters, and the exchange of the two moves of `Throw` as a theorem (now an
  inference).
- **Task 4.5.** Steerability (not connected with this step).
- **Task 4.6.** Ambiguity: rectangularity, the reduction to an initial ambiguity move, and the
  condition under which resolutions per state and per history agree beyond the embedded case
  (question B6; `Views.lean` records a tree-shaped counterexample when resolutions read
  information states).
- **Task 4.7.** Groups: `groupRecall` as the alternative to `ownerInfo`, and message actions.
- **Task 4.8.** Outsiders who randomise (question C8).
- Also outside the step: the library's main measure and its predecessors, `Examples/Hook.lean`,
  any edit of `Responsibility/`, of the core or of other trial files, the Lake library for files
  that import `Responsibility.*`, and the entries of `Trial/README.md`, `NAMES.md` and the audit,
  which the main session makes.

**Size of phase 2 (estimate).** `Unfold.lean` has about 25 declarations and 350 to 450 lines:
about 100 of definitions, 100 of lemmas on `normal` and on label counts, and 200 for the five
proofs. `Embed.lean` has about 30 declarations and 450 to 600 lines; the round trip and
`Renaming.toChain` take half of them. `Examples.lean` has about 20 declarations and 150 to 200
lines, all of them kernel checks. The definitions and the examples are already checked in scratch.
This is two working runs of an agent: the first for `Unfold.lean`, the examples and the
statements on the image, and the second for the round trip. The riskiest proof is
`roundTrip_renaming` (casts between `Fin` and the index shapes, and the order of `Step.all`).

---

## 9. Findings

1. `GTree.PosProb` lies in a module whose closure has 78 modules (question Q1). `GTree.NoUnary`
   lies in an 11-module closure. Neither is in `Tree.lean`.
2. The default of question C6 cannot be expressed as worded, because a flag cannot read where a
   move lands. With a flag per node, "a whole embedded tree is one event" fails for trees with a
   node that has both outcome and other children (question Q2).
3. The library has no relation that renames and re-indexes at nested positions. `TIso` keeps the
   index shapes, and `Ctx φ Reindex` rewrites once per branch and needs φ = `SigHom.id`.
   `RF.InvariantUnder` compares backward degrees at outcome positions and forward degrees at
   decision positions only. The round trip therefore needs `Renaming` and `Renaming.toChain`.
4. The renaming runs from the round trip into the original. Labels of S that do not occur in T
   with at least two actions vanish.
5. `Examples/Hook.lean` is not reachable without the main measure (93 modules).
6. `Path.all`, `GTree.height` (over ℚ only) and `Ix.elems_nodup` sit in closures of 45, 59 and
   20 modules, so the trial copies them.
7. `TreeViewLeaves` needs only `π.OnMenu`. `TreeViewPosProb` needs non-negative weights, because
   `normal` adds the weights of a point.
8. On embedded trees, resolution per state and per history agree. The difference that question
   B6 records arises only in the unfolding direction.
9. The toy model's degree depends on the opened set: 1/6 with both opened, 0 with the robot closed
   (question C5).
10. `Climate` dominates the build cost (74 s of 121 s).

---

## 10. Result (18 December 2026)

Phase 2 wrote the three trial files. Each compiles with `scripts/check.sh` without `sorry` and
without warnings, and `Trial.Resp.Unfold` and `Trial.Resp.Embed` are built as modules. The
library was imported module by module (15 modules, those of Section 6) and not edited.
`GTree.PosProb` is the copy of question D24, default (b). The flag wp is an argument (question
C33), and the examples use reading (a), `wpOutcomeChild`. For every theorem named below,
`#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

**`Trial/Resp/Unfold.lean`.** The definitions of Section 1.1, the copies `posB`, `PosProb`,
`height` and `allPos` with their sources, and the five statements, all proved for every model,
opened set, profile and start state: `treeView_wf` (under `WF`, `Profile.Legal` and the label
condition, question D8; perfect recall is not used), `treeView_leaves` (under `Profile.OnMenu`),
`treeView_terminal` (under `WF` and `Profile.Legal`), `treeView_noUnary` and `treeView_posProb`
(under `WF` and `Profile.Legal`). Each is an induction on the fuel of `unfold` (`unfold_wf`,
`unfold_leaves`, `unfold_terminal`, `unfold_posB`). Also proved: `mem_occLabels`, and the toy
model's view by the kernel (`toy_occLabels`, `toy_treeView_wf`, 18 leaves, every leaf a history,
`noUnaryB` and `posB`).

**`Trial/Resp/Embed.lean`.** The data of Section 3.2, the statements on the image, `rtSigHom`,
`Renaming` and the round trip, all proved: `embed_wf` (under `T.WF`),
`embed_noAbsentMindedness` (under `T.WF`), `embed_treeShaped`, `embed_ambiguityObservesState`,
`embed_instantSubmoves`, `embed_waypointBeforeEnd_iff` (under `PosProb T`),
`embed_isDecision_iff`, `occLabels_embed_wp` and `unfold_embed_wp` (the round trip does not
depend on wp), `occLabels_embed_dec`, `rtSigHom_injective`, `rtOwner_compat`,
`Renaming.noUnary_iff`, `Renaming.posProb_iff`, `Renaming.toChain`, the two lemmas on `mapO`,
`roundTrip_renaming` (under `T.WF`, `PosProb T` and `T.NoUnary`, for every profile) and
`roundTrip_needs`. The round trip is proved node by node (`rt_main`): a decision node keeps its
label up to `rtSigHom`, an ambiguity or chance node is re-indexed by position in `Ix.elems`.
`Renaming.toChain` gives one `Ctx (SigHom.id _) Reindex` step per ambiguity or chance node, lifted
through the other nodes (`lift_family`).

**`Trial/Resp/Examples.lean`.** Every statement by `decide +kernel` over ℚ. For `Throw`,
`Shoot`, `Climate` and `MinProb.T (1/4) (3/4)`, the round trip is well formed, has as many
positions as the tree, and at every position has the same degrees: variant 3 backward (all four
trees) and forward (`Shoot`), variant 0 backward (`Throw`, group {j}), variant 1 backward
(`Shoot`), variant 2 forward (`Climate`). At the image of `v6`, variant 3 backward for {i, j} is
2, proved by rewriting with the library's `Throw.Rb_odquws_v6_ij`. Failures (question D7): the
round trip of `MinProb.T 0 1` has 3 positions against 7, that of `DmuNeg.T` 7 against 11, and at
the four outcomes of `DmuNeg` variant 3 backward for {i, j} is 1 in both. On the toy model's
view, variant 3 forward at the root is 1/6 for the human and for the robot with both opened, and
0 for the human with the robot closed (question C5).

**Tests.** L13 and L15: pass (the view needs no enumeration of labels; the kernel evaluates the
library's degrees on unfolded and embedded trees). L16 and the two directions of ruling 49: pass;
every statement of Sections 2 and 3 is written against the core and the library as they are and
proved. No change of the core or of the library was needed.

**Deviations from Sections 1 to 6.** `height` and `allPos` sit in `Unfold.lean`, because the toy
model's test counts leaves with `allPos`. `treeView_embed_wp` became two lemmas
(`occLabels_embed_wp`, `unfold_embed_wp`): the two views have types that are equal only after
unfolding, so an equation between them does not elaborate. The round trip's owner map is
`ag ∘ (rtSigHom T ag wp).f` without a default agent. `rtSigHom` needs the helpers `decLabel`
and `rtAct` and the lemma `occLabels_embed_dec`. `Renaming` is a proposition. The local lemmas
`elems_length_eq` and `all_elems_iff`, the index bijection `ixEquiv`, the derivation `ctxRefl`
and the definition `ReindexStep` are new; `Embed.lean` also has about 60 proof lemmas, among them
the path length `plen` and `snoc_inj`. `embed_waypointBeforeEnd_iff` assumes `PosProb`, since a
child of probability zero is reached by no move. The pointwise statement for `Climate` is left
out.

**For the main session.** No change of `lakefile.toml` or `scripts/gate.sh`. Nothing in the three
files uses `sorry`, so `Audit/Sketch.lean` can import them once they pass the gate. Rows for
`Trial/README.md` and the names for `NAMES.md` follow Section 1.
