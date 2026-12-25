import SafeAgents.Examples.Toy

/-!
# Type-level sketches: the tree view

## The tree view (F11, C3, C4, C7, C15, C16)

The responsibility library is not a Lake dependency of this repository (plan question A1).
`TreeTarget` below is a structural copy of the target types `Responsibility.Ix`,
`Responsibility.Sig`, `Responsibility.GTree` and of the checker `Responsibility.GTree.wfB`
(`Responsibility/Tree.lean`), only so that the view type-checks and evaluates here.  In Stage 0
the same unfolding was also compiled against the real types, with a built copy of the library on
`LEAN_PATH`; the toy tree satisfies the library's own `GTree.WF`.  Once the library is a
dependency, the view imports `Responsibility.Tree` and the copy is deleted.

`EventGameForm.treeView` is a *computable* unfolding of a game form from a start state.  It shows
that the core supplies the ordered, enumerated data the tree type needs:

* children in a fixed order: the listed order of `FinDist.normal` and of the menus;
* a list of all labels: the labels of decision moves of the opened players that occur on
  histories from the start state (`EventGameForm.occLabels`), so the signature has no unused labels;
* the action shape of a label: `Ix.fin (menu length − 1)`, a function of the label (C1);
* successors of non-zero weight only, each once (`FinDist.normal`), and no node for a single
  successor or a forced move (C15, C26);
* movers that are not opened are closed by their policy and become chance nodes.

The correctness statements are given as `Prop`-valued definitions (`TreeViewWF`,
`TreeViewLeaves`): statements, not theorems.  For the toy model both hold: the first by kernel
evaluation of the checker, the second as a proposition (`Toy.toy_treeView_leaves_hist`).

## The GameTheory bridge (F12)

The data of the bridge into GameTheory, which stood at the end of this file until Stage 2, are in
`Trial/GameTheoryBridge.lean` (plan task 2.14), where they are compiled against GameTheory's types.
-/

namespace SafeAgents

/-! ### A structural copy of the target types -/

namespace TreeTarget

/-- copy of `Responsibility.Ix`: shapes of finite non-empty index types.  A shape `ι` stands for
the type `ι.T` of the indices of the children of a node: `Fin (n + 1)`, a disjoint union, or one
extra index.  It has no parameters; the result is the type of shapes. -/
inductive Ix : Type
  /-- the shape of `Fin (n + 1)`, the `n + 1` indices `0, …, n`

  * `n`: one less than the number of indices (so the shape is never empty) -/
  | fin (n : ℕ)
  /-- the shape of the disjoint union `a.T ⊕ b.T`

  * `a`, `b`: the shapes of the left and the right part -/
  | sum (a b : Ix)
  /-- the shape of `Option a.T`: the indices of `a` and one more, `none`

  * `a`: the shape that gets the extra index -/
  | opt (a : Ix)
  deriving DecidableEq

/-- copy of `Responsibility.Ix.T`: the type of indices that a shape stands for, by recursion
on the shape (its one argument, unnamed): `Fin (n + 1)`, `a.T ⊕ b.T` or `Option a.T`.  The result
is a type. -/
abbrev Ix.T : Ix → Type
  | .fin n => Fin (n + 1)
  | .sum a b => a.T ⊕ b.T
  | .opt a => Option a.T

/-- copy of `Responsibility.Ix.elems`: the list of all indices of a shape, in a fixed order
(`0, …, n`; the left part before the right; `none` first).

* `a`: the shape whose indices are listed

The result is a list of the elements of `a.T`. -/
def Ix.elems : (a : Ix) → List a.T
  | .fin n => List.finRange (n + 1)
  | .sum a b => a.elems.map Sum.inl ++ b.elems.map Sum.inr
  | .opt a => none :: a.elems.map some

/-- copy of `Responsibility.Sig`: the signature of a tree, a finite listed type `Y` of labels of
decision nodes and, for each label, the shape of its actions.  It has no parameters; the result is
the type of such signatures. -/
structure Sig where
  /-- the labels of decision nodes -/
  Y : Type
  /-- labels have decidable equality (to count a label)

  * `self`: the signature -/
  [instDecEqY : DecidableEq Y]
  /-- the list of all labels -/
  ys : List Y
  /-- every label is in the list `ys` -/
  mem_ys : ∀ y, y ∈ ys
  /-- the shape of the actions at a node of each label: the actions at `y` are `(act y).T` -/
  act : Y → Ix

attribute [instance] Sig.instDecEqY

/-- copy of `Responsibility.Sig.Act`: the actions at a decision node of a label.

* `S`: the signature of the tree
* `y`: the label of the decision node

The result is the type `(S.act y).T`. -/
abbrev Sig.Act (S : Sig) (y : S.Y) : Type := (S.act y).T

/-- copy of `Responsibility.GTree`: a finite game tree with four kinds of node, outcomes at the
leaves, decision nodes of labelled players, ambiguity nodes (whose branch no player chooses; the
library resolves them by a resolution) and chance nodes with weights.

* `S`: the signature, the labels of the decision nodes and their actions
* `O`: the outcomes at the leaves
* `K`: the scalars, the type of the chance weights

The result is the type of such trees. -/
inductive GTree (S : Sig) (O : Type) (K : Type) : Type
  /-- a leaf

  * `o`: its outcome -/
  | outcome (o : O) : GTree S O K
  /-- a decision node of the label `y`

  * `y`: the label of the node (its player is given by an owner map, outside the tree)
  * `child`: the subtree after each action at `y` -/
  | decision (y : S.Y) (child : S.Act y → GTree S O K) : GTree S O K
  /-- an ambiguity node

  * `ι`: the shape of its branches
  * `child`: the subtree of each branch -/
  | ambiguity (ι : Ix) (child : ι.T → GTree S O K) : GTree S O K
  /-- a chance node

  * `ι`: the shape of its branches
  * `p`: the probability of each branch (`wfB` asks them non-negative with sum 1)
  * `child`: the subtree of each branch -/
  | chance (ι : Ix) (p : ι.T → K) (child : ι.T → GTree S O K) : GTree S O K

variable {S : Sig} {O K : Type}

/-- the number of decision nodes with label `y`.  The library defines
`Responsibility.GTree.countLabel` as the length of `positionsWithLabel`; this direct recursion is
meant to give the same number (not checked against the library).

* `S`, `O`, `K`: the signature, the outcomes and the scalars of the tree
* `y`: the label whose decision nodes are counted

The tree (the unnamed argument) is read by recursion; the result is a natural number. -/
def GTree.countLabel (y : S.Y) : GTree S O K → ℕ
  | .outcome _ => 0
  | .decision y' child =>
      (if y' = y then 1 else 0) + ((S.act y').elems.map fun a => (child a).countLabel y).sum
  | .ambiguity ι child => (ι.elems.map fun i => (child i).countLabel y).sum
  | .chance ι _ child => (ι.elems.map fun i => (child i).countLabel y).sum

/-- copy of `Responsibility.GTree.wfB`: probabilities are non-negative and sum to one, and no
label recurs below itself.

* `S`, `O`, `K`: the signature, the outcomes and the scalars of the tree
* `[Field K]`, `[LinearOrder K]`: the sum and the order in which the weights are checked

The tree (the unnamed argument) is read by recursion; the result is `true` iff it is well formed
in that sense. -/
def GTree.wfB [Field K] [LinearOrder K] : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child =>
      ((S.act y).elems.all fun a => decide ((child a).countLabel y = 0)) &&
        (S.act y).elems.all fun a => (child a).wfB
  | .ambiguity ι child => ι.elems.all fun i => (child i).wfB
  | .chance ι p child =>
      (ι.elems.all fun i => decide (0 ≤ p i)) && decide ((ι.elems.map p).sum = 1) &&
        ι.elems.all fun i => (child i).wfB

/-- the outcomes at the leaves, in order (the order of `Ix.elems` at every node).

* `S`, `O`, `K`: the signature, the outcomes and the scalars of the tree

The tree (the unnamed argument) is read by recursion; the result is the list of its outcomes,
one per leaf. -/
def GTree.leaves : GTree S O K → List O
  | .outcome o => [o]
  | .decision y child => (S.act y).elems.flatMap fun a => (child a).leaves
  | .ambiguity ι child => ι.elems.flatMap fun i => (child i).leaves
  | .chance ι _ child => ι.elems.flatMap fun i => (child i).leaves

/-- a chance node over a list of weighted subtrees; no node for a single successor; `d` if the
list is empty.

* `S`, `O`, `K`: the signature, the outcomes and the scalars of the trees
* `[Zero K]`: the weight 0 of the default entry of `getD` (never read for an index in range)
* `d`: the default tree, returned for the empty list

Applied to a list `[(w₁, t₁), …, (wₙ, tₙ)]` (the unnamed argument) of weights and subtrees, the
result is `d` for `n = 0`, `t₁` for `n = 1`, and else the chance node with the branches
`0, …, n − 1`, the weight `wᵢ` and the subtree `tᵢ` at each. -/
def mkChance [Zero K] (d : GTree S O K) : List (K × GTree S O K) → GTree S O K
  | [] => d
  | [p] => p.2
  | p :: q :: l =>
      .chance (.fin (l.length + 1)) (fun i => ((p :: q :: l).getD i.val (0, d)).1)
        fun i => ((p :: q :: l).getD i.val (0, d)).2

/-- an ambiguity node over a list of subtrees; no node for a single successor; `d` if the list
is empty.

* `S`, `O`, `K`: the signature, the outcomes and the scalars of the trees
* `d`: the default tree, returned for the empty list

Applied to a list `[t₁, …, tₙ]` of subtrees (the unnamed argument), the result is `d` for `n = 0`,
`t₁` for `n = 1`, and else the ambiguity node with the branches `t₁, …, tₙ`. -/
def mkAmbiguity (d : GTree S O K) : List (GTree S O K) → GTree S O K
  | [] => d
  | [t] => t
  | t :: u :: l => .ambiguity (.fin (l.length + 1)) fun i => (t :: u :: l).getD i.val d

end TreeTarget

namespace EventGameForm

open TreeTarget

variable {S : GameSig} {X K : Type} (G : EventGameForm S X K)

/-- the labels of decision nodes (`EventGameForm.isDecision`: an opened player with a real choice)
that occur on histories from `x₀`, each once, in the order of `List.dedup` (which keeps the last
occurrence): the list `Sig.ys` of the view.

* `S`, `X`, `K`: the signature, the states and the scalars of the game form
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0 (to list the histories)
* `opened`: the movers whose real choices are decision nodes
* `x₀`: the start state

The result is a list of labels (event type, information state), without repetition. -/
def occLabels [Zero K] [DecidableEq K] (opened : S.M → Bool) (x₀ : X) : List S.Label :=
  ((G.histories (G.rank x₀) x₀).flatMap fun h => G.decisionLabels opened h).dedup

/-- the signature of the view: the occurring labels, with the action shape given by the menu.
The labels are the elements of `occ` (as a subtype), and a label `(e, b)` gets the shape
`Ix.fin (menu length − 1)`, one index per action of the menu `S.menu e b`.

* `S`: the signature of the game form
* `occ`: the labels that occur (in the view: `G.occLabels opened x₀`)

The result is a signature of the target tree type. -/
def treeSig (S : GameSig) (occ : List S.Label) : TreeTarget.Sig where
  Y := {l : S.Label // l ∈ occ}
  ys := occ.attach
  mem_ys := fun y => List.mem_attach occ y
  act := fun l => .fin ((S.menu l.1.1 l.1.2).length - 1)

/-- the owner map of the view (`Responsibility.OwnerMap`): the agent of a label, the owner
`S.owner e` of its event type `e`.

* `S`: the signature of the game form
* `occ`: the labels that occur, as in `treeSig`

The result is a function from the labels of the view to the movers of `S`. -/
def treeOwner (S : GameSig) (occ : List S.Label) : (treeSig S occ).Y → S.M :=
  fun l => S.owner l.1.1

/-- The unfolding with fuel `n`.  Outcomes are the histories (so undesired events can refer to
actions, C30).  One move unfolds into: a chance node over the supported draws `(e, y)`; then a
decision node (opened player), an ambiguity node (ambiguity agent), a chance node over the policy
(closed player) or nothing (chance, forced move); then a chance node over the supported landing
states.

* `S`, `X`, `K`: the signature, the states and the scalars of the game form
* `G`: the game form that is unfolded
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the normalisation of weighted lists
  (`FinDist.normal`), which merges equal entries and drops those of weight 0
* `opened`: the movers whose real choices become decision nodes
* `π`: the profile of the movers that are not opened, read at their chance nodes
* `occ`: the labels of the signature (a decision label not in `occ` gives a leaf)

Applied to the fuel `n` (at most `n` moves more are unfolded), the history `h` so far and the
current state `x`, the result is the tree of the continuations, with the histories as outcomes;
at fuel 0 it is the leaf `h`. -/
def unfold [Field K] [DecidableEq K] [DecidableEq X] (opened : S.M → Bool) (π : Profile S K)
    (occ : List S.Label) :
    ℕ → List (Move S X) → X → GTree (treeSig S occ) (List (Move S X)) K
  | 0, h, _ => .outcome h
  | n + 1, h, x =>
      mkChance (.outcome h) <| (G.pre x).normal.entries.map fun pw =>
        let e := pw.1.1
        let y := pw.1.2
        let after (a : S.A) : GTree (treeSig S occ) (List (Move S X)) K :=
          mkChance (.outcome h) <| (G.land e y a).normal.entries.map fun xw =>
            (xw.2, unfold opened π occ n (h ++ [⟨x, e, y, a, xw.1⟩]) xw.1)
        let node : GTree (treeSig S occ) (List (Move S X)) K :=
          match S.kind (S.owner e) with
          | .ambiguity => mkAmbiguity (.outcome h) ((G.menuAt e y).map after)
          | .chance => mkAmbiguity (.outcome h) (((G.menuAt e y).take 1).map after)
          | .player =>
              if G.isDecision opened e y then
                if hl : G.label e y ∈ occ then
                  .decision ⟨G.label e y, hl⟩ fun i =>
                    match (G.menuAt e y)[i.val]? with
                    | some a => after a
                    | none => .outcome h
                else .outcome h
              else if opened (S.owner e) then
                mkAmbiguity (.outcome h) (((G.menuAt e y).take 1).map after)
              else
                mkChance (.outcome h) <|
                  (π e (G.infoAt e y)).normal.entries.map fun aw => (aw.2, after aw.1)
        (pw.2, node)

/-- **The tree view**: a finite model, a start state, the opened movers and a profile for the
others give a tree over the signature of the occurring labels.  It unfolds `G` from `x₀` with
the empty history and the fuel `G.rank x₀`.

* `S`, `X`, `K`: the signature, the states and the scalars of the game form
* `G`: the game form (a finite model) that is viewed
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the normalisation of weighted lists
* `opened`: the movers whose real choices become decision nodes
* `π`: the profile of the other movers, whose choices become chance nodes
* `x₀`: the start state

The result is a tree over `treeSig S (G.occLabels opened x₀)` whose outcomes are histories. -/
def treeView [Field K] [DecidableEq K] [DecidableEq X] (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) :
    GTree (treeSig S (G.occLabels opened x₀)) (List (Move S X)) K :=
  G.unfold opened π (G.occLabels opened x₀) (G.rank x₀) [] x₀

/-- **Well-formedness of the view** (statement, not proved).  Hypotheses: the game form is
well-formed, the profile is a policy, and no absent-mindedness of the opened players holds from the
start state.  Perfect recall is not needed.  The order must fit the field operations
(`IsStrictOrderedRing`): with an arbitrary `LinearOrder` on `ℚ` the statement is false (Stage 0
check: an order that swaps `2` and `-1`).

* `S`, `X`, `K`: the signature, the states and the scalars of the game form
* `G`: the game form
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field, the order fitting
  the operations
* `[DecidableEq X]`: the normalisation of weighted lists
* `opened`: the opened movers
* `π`: the profile of the others
* `x₀`: the start state

The result is the proposition: if `G.WF`, `π.IsPolicy` and `G.NoAbsentMindedness opened x₀`, then
the checker `wfB` accepts the view. -/
def TreeViewWF [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X]
    (opened : S.M → Bool) (π : Profile S K) (x₀ : X) : Prop :=
  G.WF → π.IsPolicy → G.NoAbsentMindedness opened x₀ → (G.treeView opened π x₀).wfB = true

/-- **Every leaf of the view is a history** from the start state (statement, not proved).

* `S`, `X`, `K`: the signature, the states and the scalars of the game form
* `G`: the game form
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X]`: the normalisation of weighted lists
* `opened`: the opened movers
* `π`: the profile of the others
* `x₀`: the start state

The result is the proposition: if `G.WF` and `π.IsPolicy`, then every outcome `h` at a leaf of
the view satisfies `G.IsHistory x₀ h`. -/
def TreeViewLeaves [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X]
    (opened : S.M → Bool) (π : Profile S K) (x₀ : X) : Prop :=
  G.WF → π.IsPolicy → ∀ h ∈ (G.treeView opened π x₀).leaves, G.IsHistory x₀ h

/-
Further statements of the view, to be written against the real library (comments only, since
`Responsibility.like`, `Profile`, `Res` are not copied here):

* `Responsibility.Profile (treeSig S occ)` corresponds to pure policies of the opened players on
  the occurring labels: `σ ↦ fun e b => pure (menu e b)[σ ⟨(e, b), _⟩]`.
* `Responsibility.Res (treeView …)` chooses per node, that is per history.  A resolution of the
  core is a pure policy of the ambiguity agent on its information states, that is per state (C7).
  In general the per-state resolutions are a subset, so minima over `Res` are below and maxima
  above the per-state ones.  `G.TreeShaped x₀` is not enough for equality when resolutions read
  information states (Stage 0 check: a tree-shaped form where every per-state resolution gives
  1/2 and the per-history minimum 0).  For resolutions that read the draw itself, its event type
  and state, equality holds on tree-shaped models (`range_like_treeView_treeShaped`,
  `Trial/Resp/UnfoldCore.lean`) and fails in general (`not_PerDrawAttains`,
  `Trial/Resp/UnfoldPerState.lean`); plan question B6.
* likelihood: for `ε : List (Move S X) → Prop` decidable,
  `Responsibility.like ag Grp ε σ τ (treeView …) r
     = ((G.pathLawFrom (G.lift π') x₀).filter ε).mass`
  where `π'` is `π` updated by the pure policies of `σ`, `τ` and the resolution `r` (needs C7).
* reach probability of a node (C27): the product of the chance weights on the path to it, equal
  to `EventGameForm.prefixMass` (the mass of the histories with that prefix under `pathLawFrom`);
  the product form is `EventGameForm.pathWeight`, and `EventGameForm.PrefixWeightAgrees` is the
  statement that relates them (`Game.lean`; not proved).
-/

end EventGameForm

/-! ### The view of the toy model, evaluated by the kernel -/

namespace Toy

/-- the opened movers: both players, the human `h` and the robot `r` (the ambiguity agent is
always an ambiguity node).  The result is the indicator on the movers `Mv`. -/
def opened : Mv → Bool := fun i => decide (i = Mv.h) || decide (i = Mv.r)

/-- the labels of the view: the robot's label at `s1` and the single human label.  It states
`game.occLabels opened .s0 = [(.eR, .s1), (.eH, .sL)]`, by kernel evaluation. -/
theorem toy_occLabels : game.occLabels opened .s0 = [(.eR, .s1), (.eH, .sL)] := by
  decide +kernel

/-- the view of the toy model is well-formed in the sense of the target library: the checker
`wfB` accepts the view from `s0` with the toy profile `prof`, by kernel evaluation. -/
theorem toy_treeView_wfB : (game.treeView opened prof .s0).wfB = true := by decide +kernel

/-- it has 18 leaves: two selections of the ambiguity agent times nine histories (the length of
`leaves` of the view from `s0`, by kernel evaluation). -/
theorem toy_treeView_leaves : (game.treeView opened prof .s0).leaves.length = 18 := by
  decide +kernel

/-- every leaf is a history of the game form: the proposition `TreeViewLeaves` for the toy,
through `mem_histories`.  It states that every outcome `h` at a leaf of the view from `s0` is a
history of `game` from `s0`; the kernel checks that each leaf is listed by `game.histories`.

* `h`: an outcome at a leaf of the view from `s0`

The result is that `h` is a history of `game` from `s0`. -/
theorem toy_treeView_leaves_hist :
    ∀ h ∈ (game.treeView opened prof .s0).leaves, game.IsHistory .s0 h := by
  have hb : ((game.treeView opened prof .s0).leaves.all fun h =>
      decide (h ∈ game.histories (game.rank .s0) .s0)) = true := by decide +kernel
  intro h hh
  have hm : h ∈ game.histories (game.rank .s0) .s0 := by
    simpa using List.all_eq_true.1 hb h hh
  exact ((game.mem_histories _ _ h).1 hm).1

end Toy

/-! ### Extension point B: a set-valued staged operator (definition and locality only)

Sets of values alternate between states and state-action pairs; the three stages are a weighted
Minkowski sum, a convex hull of a union over the menu (movers in `free`) or a weighted sum over
the policy (other movers), and a weighted sum over landing states.  The sums run over the support
only: a term of weight zero is not neutral for sets (`0 • ∅ = ∅`). -/

section Hull

open Pointwise

variable {S : GameSig} {X K V α : Type} [Field K] [LinearOrder K] [AddCommGroup V]
  [Module K V]

/-- the weighted Minkowski sum over the listed points of non-zero weight:
`∑_{(a, w) listed, w ≠ 0} w • f(a)`, one term per entry of the list (a set-valued expectation;
the sets are added pointwise, `A + B = {u + v | u ∈ A, v ∈ B}`).

* `K`: the scalars, the weights
* `V`: the vector space in which the sets lie
* `α`: the points of the weighted list
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: `V` is a vector space over
  the field `K` (the order is not read here)
* `d`: the weighted list
* `f`: the set of values of each point

The result is a set in `V`. -/
def FinDist.setSum (d : FinDist K α) (f : α → Set V) : Set V :=
  ((d.entries.filter fun p => p.2 ≠ 0).map fun p => p.2 • f p.1).sum

/-- `setSum` reads `f` on the charged points only: two set functions that agree where `d` has
non-zero weight give the same sum.

* `K`, `V`, `α`: the weights, the vector space and the points, as in `FinDist.setSum`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: as in `FinDist.setSum`
* `d`: the weighted list
* `f`, `g`: the two set functions
* `h`: `f a = g a` at every point `a` that `d` charges (lists with non-zero weight)

The result is the equation `d.setSum f = d.setSum g`. -/
theorem FinDist.setSum_congr (d : FinDist K α) (f g : α → Set V)
    (h : ∀ a, d.Charges a → f a = g a) : d.setSum f = d.setSum g := by
  unfold FinDist.setSum
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  rw [h p.1 ⟨p.2, hp1, by simpa using hp2⟩]

/-- the set-valued staged recursion with contribution `cm` per move.  The value of a state is a
set of vectors: after the draw the weighted sum over `G.pre x`; at the action the convex hull of
the union over the menu (a mover in `free`), or the weighted sum over the policy `π` (any other
mover); at the landing the weighted sum over `G.land e y a` of `{cm m} + v x′`.

* `S`, `X`, `K`: the signature, the states and the scalars of the game form
* `V`: the vector space of the values
* `[Field K]`, `[LinearOrder K]`: the field of the weights and the order of `convexHull`
* `[AddCommGroup V]`, `[Module K V]`: `V` is a vector space over `K`
* `G`: the game form
* `free`: the movers whose actions are free (convex hull) rather than drawn from `π`
* `π`: the profile of the movers not in `free`
* `cm`: the vector that each move `m = ⟨x, e, y, a, x′⟩` contributes

The result is a `Staged G (Set V) (Set V) (Set V)`, all three stages valued in sets. -/
def EventGameForm.hullStaged (G : EventGameForm S X K) (free : S.M → Bool) (π : Profile S K)
    (cm : Move S X → V) : EventGameForm.Staged G (Set V) (Set V) (Set V) where
  draw x q := (G.pre x).setSum fun p => q p.1 p.2
  act _ e y q :=
    if free (S.owner e) then convexHull K (⋃ a ∈ G.menuAt e y, q a)
    else (π e (G.infoAt e y)).setSum q
  land x e y a v := (G.land e y a).setSum fun x' => {cm ⟨x, e, y, a, x'⟩} + v x'

/-- every stage reads its argument on the support only, if the profile charges menu actions
only; so the defining equation `Staged.value_eq` applies.

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the vector space of the values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: as in `hullStaged`
* `G`: the game form
* `free`: the movers whose actions are free
* `π`: the profile of the other movers
* `cm`: the contribution of each move
* `hπ`: the profile charges only actions of the menu (`OnMenu`)

The result is `(G.hullStaged free π cm).Local`: each of the three stages reads its argument at
the charged draws, actions and landing states only. -/
theorem EventGameForm.hullStaged_local (G : EventGameForm S X K) (free : S.M → Bool)
    (π : Profile S K) (cm : Move S X → V) (hπ : π.OnMenu) : (G.hullStaged free π cm).Local where
  draw x q q' h := FinDist.setSum_congr _ _ _ fun p hp => h p hp
  act x e y q q' h := by
    simp only [EventGameForm.hullStaged]
    split_ifs
    · congr 1
      exact Set.iUnion₂_congr h
    · exact FinDist.setSum_congr _ _ _ fun a ha => h a (hπ e _ a ha)
  land x e y a v v' h :=
    FinDist.setSum_congr (G.land e y a) (fun x' => {cm ⟨x, e, y, a, x'⟩} + v x')
      (fun x' => {cm ⟨x, e, y, a, x'⟩} + v' x') fun x' hx' => by rw [h x' hx']

end Hull

end SafeAgents
