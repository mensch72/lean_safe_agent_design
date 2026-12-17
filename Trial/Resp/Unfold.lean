import SafeAgents.Examples.Toy
import Responsibility.Results.Convention

/-!
# Trial: the unfolding into the responsibility library's own trees (task 2.3)

The specification is `notes/responsibility-bridge.md`, Sections 1.1 and 2.  The extensive-form
view of `Trial/CoreSketch/Views.lean` (L16), written against `Responsibility.GTree` instead of the
structural copy `TreeTarget`.  The library is imported module by module and never edited; its
namespace is not opened (plan Section 8.6, rule 25).

* `occLabels`, `treeSig`, `treeOwner`, `mkChance`, `mkAmbiguity`, `unfold`, `treeView`: the
  definitions of `Views.lean`, with the model as an explicit argument.
* the statements `TreeViewWF`, `TreeViewLeaves`, `TreeViewTerminal`, `TreeViewNoUnary`,
  `TreeViewPosProb` and their proofs `treeView_wf`, `treeView_leaves`, `treeView_terminal`,
  `treeView_noUnary`, `treeView_posProb`.
* `posB`, `PosProb`, `height`, `allPos`: copies of library declarations that sit in heavy
  modules (question D24; `DECISIONS.md` Section 6, plan rule 28), each with its source.
* the toy model's view, evaluated by the kernel.
-/

namespace SafeAgents.Resp

/-! ### Copies of library declarations (plan rule 28; `DECISIONS.md` Section 6) -/

section Copies

variable {Sg : Responsibility.Sig} {O K : Type}

/-- `true` iff every chance probability is strictly positive.  Copy of `GTree.posB` of
`Responsibility/Results/PContPos.lean` (question D24; that module closes over 78 modules).
Mathematically the test `∀ chance nodes, ∀ i, p(i) > 0` on the tree.

* `Sg`: the tree signature of the library (labels and their actions)
* `O`: the outcomes of the tree
* `K`: the scalars, the type of the chance probabilities
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order in which `0 < p i` is decided

The tree (the unnamed argument) is read by recursion; the result is `true` iff every probability
`p i` at every chance node is strictly positive. -/
def posB [Field K] [LinearOrder K] : Responsibility.GTree Sg O K → Bool
  | .outcome _ => true
  | .decision y child => (Sg.act y).elems.all fun a => posB (child a)
  | .ambiguity ι child => ι.elems.all fun i => posB (child i)
  | .chance ι p child =>
      (ι.elems.all fun i => decide (0 < p i)) && ι.elems.all fun i => posB (child i)

/-- all chance probabilities are strictly positive.  Copy of `GTree.PosProb` of
`Responsibility/Results/PContPos.lean` (question D24).

* `Sg`, `O`, `K`: the tree signature, the outcomes and the scalars, as in `posB`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the probabilities
* `t`: the tree that is tested

The result is the proposition `posB t = true`. -/
def PosProb [Field K] [LinearOrder K] (t : Responsibility.GTree Sg O K) : Prop := posB t = true

/-- the height of a tree: 0 at an outcome, otherwise one more than the highest child.  Local
version of `GTree.height` of `Responsibility/Results/FiniteOrbit.lean` (59 modules, over ℚ
only), for every scalar type.
Mathematically `height(o) = 0` and `height(node) = 1 + max_c height(c)` over the successors `c`.

* `Sg`, `O`, `K`: the tree signature, the outcomes and the scalars of the tree

The tree (the unnamed argument) is read by recursion; the result is a natural number. -/
def height : Responsibility.GTree Sg O K → ℕ
  | .outcome _ => 0
  | .decision y child => 1 + ((Sg.act y).elems.map fun a => height (child a)).foldr max 0
  | .ambiguity ι child => 1 + (ι.elems.map fun i => height (child i)).foldr max 0
  | .chance ι _ child => 1 + (ι.elems.map fun i => height (child i)).foldr max 0

/-- all positions of a tree, the root first, then depth first in the order of `Step.all`.
Copy of `Path.all` of `Responsibility/Results/NSR_odrsuw.lean` (45 modules).

* `Sg`, `O`, `K`: the tree signature, the outcomes and the scalars of `t`
* `t`: the tree whose positions are listed

The result is the list of the positions `Responsibility.Path t`, each once. -/
def allPos : (t : Responsibility.GTree Sg O K) → List (Responsibility.Path t)
  | .outcome _ => [.here]
  | .decision y child =>
      .here :: (Sg.act y).elems.flatMap fun a =>
        (allPos (child a)).map fun q => .cons (t := .decision y child) (.dec a) q
  | .ambiguity ι child =>
      .here :: ι.elems.flatMap fun i =>
        (allPos (child i)).map fun q => .cons (t := .ambiguity ι child) (.amb i) q
  | .chance ι p child =>
      .here :: ι.elems.flatMap fun i =>
        (allPos (child i)).map fun q => .cons (t := .chance ι p child) (.chn i) q

end Copies

/-! ### The unfolding -/

section Unfold

variable {S : GameSig} {X K : Type}

/-- the labels of decision moves (`EventGameForm.isDecision`: an opened player with a real
choice) that occur on histories from `x₀`, each once, in the order of `List.dedup`: the list
`Sig.ys` of the view.
Mathematically the set `{label(m) | m a decision move on a history from x₀ of at most rank(x₀)
moves}` (see `mem_occLabels`), listed.

* `S`: the signature of the event game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars, the type of the weights
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0 to find the charged draws
* `G`: the finite model, an event game form
* `opened`: the opened movers, as an indicator: their moves become decisions of the tree
* `x₀`: the start state

The result is a list of labels `(e, b)` (event type, information state), without repetitions. -/
def occLabels [Zero K] [DecidableEq K] (G : EventGameForm S X K) (opened : S.M → Bool) (x₀ : X) :
    List S.Label :=
  ((G.histories (G.rank x₀) x₀).flatMap fun h => G.decisionLabels opened h).dedup

/-- a label occurs iff it is the label of a decision move of an opened player on a history from
`x₀` of at most `rank x₀` moves.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Semiring K]`, `[DecidableEq K]`: the arithmetic of the weights and their comparison with 0
* `G`: the finite model
* `opened`: the opened movers
* `x₀`: the start state
* `l`: the label asked about

The result is the equivalence `l ∈ occLabels G opened x₀ ↔ ∃ h, G.IsHistory x₀ h ∧ h.length ≤
G.rank x₀ ∧ l ∈ G.decisionLabels opened h`. -/
theorem mem_occLabels [Semiring K] [DecidableEq K] (G : EventGameForm S X K)
    (opened : S.M → Bool) (x₀ : X) (l : S.Label) :
    l ∈ occLabels G opened x₀ ↔
      ∃ h, G.IsHistory x₀ h ∧ h.length ≤ G.rank x₀ ∧ l ∈ G.decisionLabels opened h := by
  simp only [occLabels, List.mem_dedup, List.mem_flatMap, EventGameForm.mem_histories]
  constructor
  · rintro ⟨h, ⟨hh, hl⟩, hm⟩
    exact ⟨h, hh, hl, hm⟩
  · rintro ⟨h, hh, hl, hm⟩
    exact ⟨h, ⟨hh, hl⟩, hm⟩

/-- the signature of the view: the occurring labels, with the action shape given by the menu.
Mathematically the signature whose information-set labels are the members of `occ`; a label
`l = (e, b)` has the actions `Fin (|menu e b| − 1 + 1)`, the positions in its menu.

* `S`: the signature of the event game form
* `occ`: the labels that become the information sets of the tree (in the view `occLabels`)

The result is a tree signature of the library (`Responsibility.Sig`). -/
def treeSig (S : GameSig) (occ : List S.Label) : Responsibility.Sig where
  Y := {l : S.Label // l ∈ occ}
  ys := occ.attach
  mem_ys := fun y => List.mem_attach occ y
  act := fun l => .fin ((S.menu l.1.1 l.1.2).length - 1)

/-- the owner map of the view: the owner of the label's event type.

* `S`: the signature of the event game form
* `occ`: the labels of the tree signature `treeSig S occ`

The result is the owner map that sends a label `(e, b)` to `S.owner e`, a mover of `S`. -/
def treeOwner (S : GameSig) (occ : List S.Label) : Responsibility.OwnerMap (treeSig S occ) S.M :=
  fun l => S.owner l.1.1

variable {Sg : Responsibility.Sig} {O : Type}

/-- a chance node from a list of (weight, subtree) pairs: `d` for the empty list, the subtree
itself for one entry (no unary node, question D7).

* `K`: the scalars, the type of the weights
* `Sg`, `O`: the tree signature and the outcomes of the trees
* `[Zero K]`: the arithmetic of the weights (the default `0` of `getD`)
* `d`: the default tree, the result for the empty list

Applied to a list `[(w₁, t₁), …, (wₙ, tₙ)]` (the unnamed argument) of weights and subtrees, the
result is `d` for `n = 0`, `t₁` for `n = 1`, and otherwise the chance node with the probabilities
`wᵢ` and the successors `tᵢ`. -/
def mkChance [Zero K] (d : Responsibility.GTree Sg O K) :
    List (K × Responsibility.GTree Sg O K) → Responsibility.GTree Sg O K
  | [] => d
  | [p] => p.2
  | p :: q :: l =>
      .chance (.fin (l.length + 1)) (fun i => ((p :: q :: l).getD i.val (0, d)).1)
        fun i => ((p :: q :: l).getD i.val (0, d)).2

/-- an ambiguity node from a list of subtrees, contracted in the same way.

* `K`: the scalars of the trees
* `Sg`, `O`: the tree signature and the outcomes of the trees
* `d`: the default tree, the result for the empty list

Applied to a list `[t₁, …, tₙ]` of subtrees (the unnamed argument), the result is `d` for
`n = 0`, `t₁` for `n = 1`, and otherwise the ambiguity node with the successors `tᵢ`. -/
def mkAmbiguity (d : Responsibility.GTree Sg O K) :
    List (Responsibility.GTree Sg O K) → Responsibility.GTree Sg O K
  | [] => d
  | [t] => t
  | t :: u :: l => .ambiguity (.fin (l.length + 1)) fun i => (t :: u :: l).getD i.val d

/-- **The unfolding** with fuel `n`, from the history `h` at the state `x`.  Outcomes are the
histories.  One move unfolds into: a chance node over the supported draws `(e, y)`; then a
decision node (opened player at a decision move), an ambiguity node (ambiguity agent), a chance
node over the policy (closed player) or nothing (chance, forced move); then a chance node over
the supported landing states.  Nodes with one successor are contracted.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic of the weights, and the equality
  tests on weights and states that collect the draws and the landing states
* `G`: the finite model, an event game form
* `opened`: the opened movers: their decision moves become decision nodes
* `π`: the profile: the closed players' moves become chance nodes over its probabilities
* `occ`: the labels of the tree signature `treeSig S occ`

Its three unnamed arguments are, in order, the fuel `n : ℕ` (the depth left), the history `h` so
far (a list of moves) and the current state `x`.  The result is a tree over `treeSig S occ` whose
outcomes are histories, with scalars `K`. -/
def unfold [Field K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K)
    (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label) :
    ℕ → List (Move S X) → X → Responsibility.GTree (treeSig S occ) (List (Move S X)) K
  | 0, h, _ => .outcome h
  | n + 1, h, x =>
      mkChance (.outcome h) <| (G.pre x).normal.entries.map fun pw =>
        let e := pw.1.1
        let y := pw.1.2
        let after (a : S.A) : Responsibility.GTree (treeSig S occ) (List (Move S X)) K :=
          mkChance (.outcome h) <| (G.land e y a).normal.entries.map fun xw =>
            (xw.2, unfold G opened π occ n (h ++ [⟨x, e, y, a, xw.1⟩]) xw.1)
        let node : Responsibility.GTree (treeSig S occ) (List (Move S X)) K :=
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

/-- **The tree view**: a finite model, the opened movers, a profile for the others and a start
state give a tree over the signature of the occurring labels (L16).

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the equality tests that
  `unfold` needs
* `G`: the finite model, an event game form
* `opened`: the opened movers, who choose in the tree
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is `unfold G opened π (occLabels G opened x₀) (G.rank x₀) [] x₀`: a tree whose
outcomes are the histories from `x₀`. -/
def treeView [Field K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K)
    (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Responsibility.GTree (treeSig S (occLabels G opened x₀)) (List (Move S X)) K :=
  unfold G opened π (occLabels G opened x₀) (G.rank x₀) [] x₀

/-! ### The statements -/

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X]

/-- **Well-formedness of the view**: the model is well formed, the profile is a policy, and the
label condition holds for the opened players from `x₀` (question D8); perfect recall is not
needed.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic, the order
  and the equality tests of the view and of the laws
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is the proposition `G.WF → π.IsPolicy → G.NoAbsentMindedness opened x₀ → (treeView G
opened π x₀).WF`. -/
def TreeViewWF (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  G.WF → π.IsPolicy → G.NoAbsentMindedness opened x₀ → (treeView G opened π x₀).WF

/-- **Every leaf is a history** from `x₀`; only the profile's menus are needed.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the equality tests of the
  view
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is the proposition: if `π` is on the menus (`π.OnMenu`), then every outcome `h` of the
view at a position `q` (`q.outcome? = some h`) is a history of `G` from `x₀`. -/
def TreeViewLeaves (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  π.OnMenu → ∀ (q : Responsibility.Path (treeView G opened π x₀)) (h : List (Move S X)),
    q.outcome? = some h → G.IsHistory x₀ h

/-- **Every leaf is a whole play**: the history ends in a terminal state.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic, the order
  and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is the proposition: if `G` is well formed and `π` is a policy, then for every outcome
`h` of the view the end state `endState x₀ h` is terminal. -/
def TreeViewTerminal (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  G.WF → π.IsPolicy → ∀ (q : Responsibility.Path (treeView G opened π x₀)) (h : List (Move S X)),
    q.outcome? = some h → G.isTerminal (EventGameForm.endState x₀ h) = true

/-- **No unary node** (question D7), without hypotheses.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the equality tests of the
  view
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is the proposition `(treeView G opened π x₀).NoUnary`: no node has exactly one
successor. -/
def TreeViewNoUnary (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  (treeView G opened π x₀).NoUnary

/-- **No branch of probability zero** (question D7).

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic, the order
  and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is the proposition `G.WF → π.IsPolicy → PosProb (treeView G opened π x₀)`. -/
def TreeViewPosProb (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  G.WF → π.IsPolicy → PosProb (treeView G opened π x₀)

/-! ### Proofs -/

section Lemmas

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a chance node built by `mkChance` has no unary node if the default and the subtrees have none.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`: the arithmetic of the weights
* `d`: the default tree
* `hd`: the hypothesis that `d` has no unary node
* `l`: the list of (weight, subtree) pairs

With the unnamed hypothesis that no subtree of `l` has a unary node, the result is
`(mkChance d l).NoUnary`. -/
theorem mkChance_noUnary {d : Responsibility.GTree Sg O K} (hd : d.NoUnary) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, p.2.NoUnary) →
      (mkChance d l).NoUnary
  | [], _ => hd
  | [p], h => h p (by simp)
  | p :: q :: l, h => by
      simp only [mkChance, Responsibility.GTree.NoUnary]
      refine ⟨by simp [Responsibility.Ix.elems], fun i => ?_⟩
      rw [List.getD_eq_getElem?_getD]
      cases hx : (p :: q :: l)[i.val]? with
      | none => exact hd
      | some x => exact h x (List.mem_of_getElem? hx)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- an ambiguity node built by `mkAmbiguity` has no unary node if the default and the subtrees have
none.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `d`: the default tree
* `hd`: the hypothesis that `d` has no unary node
* `l`: the list of subtrees

With the unnamed hypothesis that no tree of `l` has a unary node, the result is
`(mkAmbiguity d l).NoUnary`. -/
theorem mkAmbiguity_noUnary {d : Responsibility.GTree Sg O K} (hd : d.NoUnary) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, t.NoUnary) → (mkAmbiguity d l).NoUnary
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      simp only [mkAmbiguity, Responsibility.GTree.NoUnary]
      refine ⟨by simp [Responsibility.Ix.elems], fun i => ?_⟩
      rw [List.getD_eq_getElem?_getD]
      cases hx : (t :: u :: l)[i.val]? with
      | none => exact hd
      | some x => exact h x (List.mem_of_getElem? hx)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the unfolding has no unary node, for every fuel, history and state.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `occ`: the labels of the tree signature
* `n`: the fuel
* `h`: the history so far
* `x`: the current state

The result is `(unfold G opened π occ n h x).NoUnary`. -/
theorem unfold_noUnary (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (occ : List S.Label) :
    ∀ n h x, (unfold G opened π occ n h x).NoUnary
  | 0, _, _ => trivial
  | n + 1, h, x => by
      have hafter : ∀ (e : S.E) (y : X) (a : S.A),
          (mkChance (.outcome h) <| (G.land e y a).normal.entries.map fun xw =>
            (xw.2, unfold G opened π occ n (h ++ [⟨x, e, y, a, xw.1⟩]) xw.1)).NoUnary := by
        intro e y a
        refine mkChance_noUnary (d := .outcome h) trivial _ ?_
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨xw, -, rfl⟩ := hp
        exact unfold_noUnary G opened π occ n _ _
      simp only [unfold]
      refine mkChance_noUnary (d := .outcome h) trivial _ ?_
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, -, rfl⟩ := hp
      dsimp only
      split
      · refine mkAmbiguity_noUnary (d := .outcome h) trivial _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, -, rfl⟩ := ht
        exact hafter _ _ a
      · refine mkAmbiguity_noUnary (d := .outcome h) trivial _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, -, rfl⟩ := ht
        exact hafter _ _ a
      · split
        · rename_i hdec
          split
          · simp only [Responsibility.GTree.NoUnary]
            refine ⟨?_, fun i => ?_⟩
            · simp only [EventGameForm.isDecision, Bool.and_eq_true, decide_eq_true_eq] at hdec
              simp only [treeSig, Responsibility.Ix.elems, List.length_finRange]
              have := hdec.2
              simp only [EventGameForm.menuAt, EventGameForm.label] at this ⊢
              omega
            · split
              · exact hafter _ _ _
              · trivial
          · trivial
        · split
          · refine mkAmbiguity_noUnary (d := .outcome h) trivial _ ?_
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨a, -, rfl⟩ := ht
            exact hafter _ _ a
          · refine mkChance_noUnary (d := .outcome h) trivial _ ?_
            intro p hp
            simp only [List.mem_map] at hp
            obtain ⟨aw, -, rfl⟩ := hp
            exact hafter _ _ _

end Lemmas

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the view has no unary node, for every model, opened set, profile and start state.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `treeView`
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is `TreeViewNoUnary G opened π x₀`. -/
theorem treeView_noUnary (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : TreeViewNoUnary G opened π x₀ :=
  unfold_noUnary G opened π _ _ _ _

/-! #### Leaves are histories -/

section Leaves

/-- every outcome of the tree satisfies `P`.
Mathematically `∀ o ∈ outcomes(t), P(o)`.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes of `t`
* `P`: the property of outcomes
* `t`: the tree whose outcomes are tested

The result is the proposition that every position `q` of `t` with `q.outcome? = some o` has
`P o`. -/
def AllLeaves (P : O → Prop) (t : Responsibility.GTree Sg O K) : Prop :=
  ∀ (q : Responsibility.Path t) (o : O), q.outcome? = some o → P o

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- an outcome node satisfies `AllLeaves P` if its outcome satisfies `P`.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `P`: the property of outcomes
* `o`: the outcome of the node
* `h`: the hypothesis `P o`

The result is `AllLeaves P (.outcome o)`. -/
theorem allLeaves_outcome {P : O → Prop} {o : O} (h : P o) :
    AllLeaves (Sg := Sg) (K := K) P (.outcome o) := by
  intro q o' hq
  cases q with
  | here =>
      simp only [Responsibility.Path.outcome?, Responsibility.Path.subtree_here,
        Option.some.injEq] at hq
      exact hq ▸ h
  | cons s q => cases s

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkChance` keeps `AllLeaves P` from the default and the subtrees.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`: the arithmetic of the weights
* `P`: the property of outcomes
* `d`: the default tree
* `hd`: the hypothesis `AllLeaves P d`
* `l`: the list of (weight, subtree) pairs

With the unnamed hypothesis that every subtree of `l` satisfies `AllLeaves P`, the result is
`AllLeaves P (mkChance d l)`. -/
theorem mkChance_allLeaves {P : O → Prop} {d : Responsibility.GTree Sg O K}
    (hd : AllLeaves P d) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, AllLeaves P p.2) →
      AllLeaves P (mkChance d l)
  | [], _ => hd
  | [p], h => h p (by simp)
  | p :: q :: l, h => by
      intro r o hr
      cases r with
      | here => simp [mkChance, Responsibility.Path.outcome?] at hr
      | cons s r =>
          cases s with
          | chn i =>
              simp only [Responsibility.Step.target] at r
              have key : AllLeaves P ((p :: q :: l).getD i.val (0, d)).2 := by
                rw [List.getD_eq_getElem?_getD]
                cases hx : (p :: q :: l)[i.val]? with
                | none => exact hd
                | some x => exact h x (List.mem_of_getElem? hx)
              exact key r o hr

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkAmbiguity` keeps `AllLeaves P` from the default and the subtrees.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `P`: the property of outcomes
* `d`: the default tree
* `hd`: the hypothesis `AllLeaves P d`
* `l`: the list of subtrees

With the unnamed hypothesis that every tree of `l` satisfies `AllLeaves P`, the result is
`AllLeaves P (mkAmbiguity d l)`. -/
theorem mkAmbiguity_allLeaves {P : O → Prop} {d : Responsibility.GTree Sg O K}
    (hd : AllLeaves P d) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, AllLeaves P t) →
      AllLeaves P (mkAmbiguity d l)
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      intro r o hr
      cases r with
      | here => simp [mkAmbiguity, Responsibility.Path.outcome?] at hr
      | cons s r =>
          cases s with
          | amb i =>
              simp only [Responsibility.Step.target] at r
              have key : AllLeaves P ((t :: u :: l).getD i.val d) := by
                rw [List.getD_eq_getElem?_getD]
                cases hx : (t :: u :: l)[i.val]? with
                | none => exact hd
                | some x => exact h x (List.mem_of_getElem? hx)
              exact key r o hr

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a decision node satisfies `AllLeaves P` if all its successors do.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `P`: the property of outcomes
* `y`: the label of the decision node
* `child`: the successors, one for each action of `y`
* `h`: the hypothesis that every successor `child a` satisfies `AllLeaves P`

The result is `AllLeaves P (.decision y child)`. -/
theorem decision_allLeaves {P : O → Prop} {y : Sg.Y}
    {child : Sg.Act y → Responsibility.GTree Sg O K} (h : ∀ a, AllLeaves P (child a)) :
    AllLeaves P (.decision y child) := by
  intro r o hr
  cases r with
  | here => simp [Responsibility.Path.outcome?] at hr
  | cons s r =>
      cases s with
      | dec a => exact h a r o hr

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X] in
/-- a point listed by the canonical form is charged.

* `K`: the scalars
* `[Field K]`, `[DecidableEq K]`: the arithmetic and the equality test of the weights
* `α`: the points
* `[DecidableEq α]`: the equality test of points that the canonical form needs
* `d`: the weighted list
* `p`: the entry, a point with its weight
* `hp`: the hypothesis that `p` is an entry of `d.normal`

The result is `d.Charges p.1`. -/
theorem charges_of_mem_normal {α : Type} [DecidableEq α] {d : FinDist K α} {p : α × K}
    (hp : p ∈ d.normal.entries) : d.Charges p.1 := by
  simp only [FinDist.normal, List.mem_map, List.mem_dedup] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  exact (FinDist.mem_support_iff d a).1 ha

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a history extended by a move from its end is a history.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`: the arithmetic of the weights
* `G`: the event game form
* `h`: the history
* `x₀`: its start state
* `m`: the move appended

With the three unnamed hypotheses `G.IsHistory x₀ h`, `m.src = endState x₀ h` and `G.IsMove m`,
the result is `G.IsHistory x₀ (h ++ [m])`. -/
theorem isHistory_snoc (G : EventGameForm S X K) :
    ∀ (h : List (Move S X)) (x₀ : X) (m : Move S X), G.IsHistory x₀ h →
      m.src = EventGameForm.endState x₀ h → G.IsMove m → G.IsHistory x₀ (h ++ [m])
  | [], _, m, _, hs, hm => ⟨by simpa [EventGameForm.endState] using hs, hm, trivial⟩
  | m' :: h, x₀, m, hh, hs, hm => by
      refine ⟨hh.1, hh.2.1, isHistory_snoc G h m'.dst m hh.2.2 ?_ hm⟩
      rw [hs, EventGameForm.endState_cons]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- every outcome of the unfolding from a history is a history, for a profile on the menus.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `hπ`: the hypothesis that `π` gives weight only to actions of the menus (`π.OnMenu`)
* `occ`: the labels of the tree signature
* `x₀`: the start state
* `n`: the fuel
* `h`: the history so far
* `x`: the current state

With the unnamed hypotheses `G.IsHistory x₀ h` and `endState x₀ h = x`, the result is
`AllLeaves (G.IsHistory x₀) (unfold G opened π occ n h x)`. -/
theorem unfold_leaves (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (hπ : π.OnMenu) (occ : List S.Label) (x₀ : X) :
    ∀ n h x, G.IsHistory x₀ h → EventGameForm.endState x₀ h = x →
      AllLeaves (G.IsHistory x₀) (unfold G opened π occ n h x)
  | 0, _, _, hh, _ => allLeaves_outcome hh
  | n + 1, h, x, hh, hx => by
      have hd : AllLeaves (Sg := treeSig S occ) (K := K) (G.IsHistory x₀) (.outcome h) :=
        allLeaves_outcome hh
      simp only [unfold]
      refine mkChance_allLeaves hd _ ?_
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, hpw, rfl⟩ := hp
      have hpre := charges_of_mem_normal hpw
      have hafter : ∀ a ∈ G.menuAt pw.1.1 pw.1.2,
          AllLeaves (G.IsHistory x₀)
            (mkChance (.outcome h) <| (G.land pw.1.1 pw.1.2 a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π occ n (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1)) := by
        intro a ha
        refine mkChance_allLeaves hd _ ?_
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨xw, hxw, rfl⟩ := hp
        refine unfold_leaves G opened π hπ occ x₀ n _ _ ?_ ?_
        · exact isHistory_snoc G h x₀ _ hh hx.symm ⟨hpre, ha, charges_of_mem_normal hxw⟩
        · simp [EventGameForm.endState]
      dsimp only
      split
      · refine mkAmbiguity_allLeaves hd _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter a ha
      · refine mkAmbiguity_allLeaves hd _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter a (List.mem_of_mem_take ha)
      · split
        · split
          · refine decision_allLeaves fun i => ?_
            split
            · rename_i a ha
              exact hafter a (List.mem_of_getElem? ha)
            · exact hd
          · exact hd
        · split
          · refine mkAmbiguity_allLeaves hd _ ?_
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨a, ha, rfl⟩ := ht
            exact hafter a (List.mem_of_mem_take ha)
          · refine mkChance_allLeaves hd _ ?_
            intro p hp
            simp only [List.mem_map] at hp
            obtain ⟨aw, haw, rfl⟩ := hp
            exact hafter aw.1 (hπ _ _ _ (charges_of_mem_normal haw))

end Leaves

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- every leaf of the view is a history from `x₀`, for a profile on the menus.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `treeView`
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is `TreeViewLeaves G opened π x₀`. -/
theorem treeView_leaves (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : TreeViewLeaves G opened π x₀ := by
  intro hπ q h hq
  exact unfold_leaves G opened π hπ _ x₀ _ [] x₀ trivial rfl q h hq

/-! #### Leaves are whole plays -/

section Terminal

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkChance` with a list that is not empty satisfies `AllLeaves P` if its subtrees do, whatever
the default is.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`: the arithmetic of the weights
* `P`: the property of outcomes
* `d`: the default tree (not read for a list that is not empty)
* `l`: the list of (weight, subtree) pairs

With the unnamed hypotheses `l ≠ []` and that every subtree of `l` satisfies `AllLeaves P`, the
result is `AllLeaves P (mkChance d l)`. -/
theorem mkChance_allLeaves_of_ne_nil {P : O → Prop} {d : Responsibility.GTree Sg O K} :
    ∀ l : List (K × Responsibility.GTree Sg O K), l ≠ [] → (∀ p ∈ l, AllLeaves P p.2) →
      AllLeaves P (mkChance d l)
  | [], hl, _ => absurd rfl hl
  | [p], _, h => h p (by simp)
  | p :: q :: l, _, h => by
      intro r o hr
      cases r with
      | here => simp [mkChance, Responsibility.Path.outcome?] at hr
      | cons s r =>
          cases s with
          | chn i =>
              simp only [Responsibility.Step.target] at r
              have hi : i.val < (p :: q :: l).length := by
                have := i.isLt
                simpa using this
              have key : AllLeaves P ((p :: q :: l).getD i.val (0, d)).2 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
                exact h _ (List.getElem_mem hi)
              exact key r o hr

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkAmbiguity` with a list that is not empty satisfies `AllLeaves P` if its trees do.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `P`: the property of outcomes
* `d`: the default tree (not read for a list that is not empty)
* `l`: the list of subtrees

With the unnamed hypotheses `l ≠ []` and that every tree of `l` satisfies `AllLeaves P`, the
result is `AllLeaves P (mkAmbiguity d l)`. -/
theorem mkAmbiguity_allLeaves_of_ne_nil {P : O → Prop} {d : Responsibility.GTree Sg O K} :
    ∀ l : List (Responsibility.GTree Sg O K), l ≠ [] → (∀ t ∈ l, AllLeaves P t) →
      AllLeaves P (mkAmbiguity d l)
  | [], hl, _ => absurd rfl hl
  | [t], _, h => h t (by simp)
  | t :: u :: l, _, h => by
      intro r o hr
      cases r with
      | here => simp [mkAmbiguity, Responsibility.Path.outcome?] at hr
      | cons s r =>
          cases s with
          | amb i =>
              simp only [Responsibility.Step.target] at r
              have hi : i.val < (t :: u :: l).length := by
                have := i.isLt
                simpa using this
              have key : AllLeaves P ((t :: u :: l).getD i.val d) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
                exact h _ (List.getElem_mem hi)
              exact key r o hr

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X] in
/-- the canonical form of a list that charges a point is not empty.

* `K`: the scalars
* `[Field K]`, `[DecidableEq K]`: the arithmetic and the equality test of the weights
* `α`: the points
* `[DecidableEq α]`: the equality test of points
* `d`: the weighted list
* `a`: the point
* `h`: the hypothesis that `d` charges `a`

The result is `d.normal.entries ≠ []`. -/
theorem normal_ne_nil_of_charges {α : Type} [DecidableEq α] {d : FinDist K α} {a : α}
    (h : d.Charges a) : d.normal.entries ≠ [] := by
  have : a ∈ d.support.dedup := List.mem_dedup.2 ((FinDist.mem_support_iff d a).2 h)
  simp only [FinDist.normal, ne_eq, List.map_eq_nil_iff]
  exact List.ne_nil_of_mem this

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a weighted list of mass one charges a point.

* `K`: the scalars
* `[Field K]`: the arithmetic of the weights
* `α`: the points
* `d`: the weighted list
* `h`: the hypothesis `d.mass = 1`

The result is a point `a` with `d.Charges a`. -/
theorem exists_charges_of_mass {α : Type} {d : FinDist K α} (h : d.mass = 1) :
    ∃ a, d.Charges a := by
  by_contra hne
  have h0 : d.mass = 0 := List.sum_eq_zero fun w hw => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    by_contra hw0
    exact hne ⟨p.1, p.2, hp, hw0⟩
  rw [h] at h0
  exact one_ne_zero h0

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a state of rank zero of a well-formed model is terminal.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the laws
* `G`: the finite model
* `hG`: the hypothesis that `G` is well formed
* `x`: the state
* `hx`: the hypothesis that the rank of `x` is 0

The result is `G.isTerminal x = true`. -/
theorem isTerminal_of_rank_zero (G : EventGameForm S X K) (hG : G.WF) {x : X}
    (hx : G.rank x = 0) : G.isTerminal x = true := by
  rcases hG.pre_mass x with ht | hm
  · exact ht
  · exfalso
    obtain ⟨p, hp⟩ := exists_charges_of_mass hm
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok x p hp).1
    obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob x p hp a ha).2
    have := hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩
    simp only at this
    omega

omit [IsStrictOrderedRing K] in
/-- every outcome of the unfolding with enough fuel ends in a terminal state.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `TreeViewTerminal`
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `x₀`: the start state
* `n`: the fuel
* `h`: the history so far
* `x`: the current state

With the unnamed hypotheses `G.IsHistory x₀ h`, `endState x₀ h = x` and `G.rank x ≤ n`, the
result is that every outcome `h'` of `unfold G opened π (occLabels G opened x₀) n h x` has a
terminal end state `endState x₀ h'`. -/
theorem unfold_terminal (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X) :
    ∀ n h x, G.IsHistory x₀ h → EventGameForm.endState x₀ h = x → G.rank x ≤ n →
      AllLeaves (fun h' => G.isTerminal (EventGameForm.endState x₀ h') = true)
        (unfold G opened π (occLabels G opened x₀) n h x)
  | 0, _, _, _, hx, hr =>
      allLeaves_outcome (by rw [hx]; exact isTerminal_of_rank_zero G hG (by omega))
  | n + 1, h, x, hh, hx, hr => by
      simp only [unfold]
      by_cases ht : G.isTerminal x = true
      · have hnil : (G.pre x).normal.entries = [] := by
          have : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
          simp [FinDist.normal, FinDist.support, this]
        rw [hnil]
        exact allLeaves_outcome (by rw [hx]; exact ht)
      have hmass : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left ht
      obtain ⟨p₀, hp₀⟩ := exists_charges_of_mass hmass
      refine mkChance_allLeaves_of_ne_nil _
        (by simpa using normal_ne_nil_of_charges hp₀) ?_
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, hpw, rfl⟩ := hp
      have hpre := charges_of_mem_normal hpw
      have hmenu := (hG.menu_ok x pw.1 hpre).1
      have hafter : ∀ a ∈ G.menuAt pw.1.1 pw.1.2,
          AllLeaves (fun h' => G.isTerminal (EventGameForm.endState x₀ h') = true)
            (mkChance (.outcome h) <| (G.land pw.1.1 pw.1.2 a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π (occLabels G opened x₀) n
                (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1)) := by
        intro a ha
        obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob x pw.1 hpre a ha).2
        refine mkChance_allLeaves_of_ne_nil _
          (by simpa using normal_ne_nil_of_charges hx') ?_
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨xw, hxw, rfl⟩ := hp
        have hmv : G.IsMove ⟨x, pw.1.1, pw.1.2, a, xw.1⟩ :=
          ⟨hpre, ha, charges_of_mem_normal hxw⟩
        refine unfold_terminal G opened π hG hπ x₀ n _ _ ?_ ?_ ?_
        · exact isHistory_snoc G h x₀ _ hh hx.symm hmv
        · simp [EventGameForm.endState]
        · have := hG.rank_lt _ hmv
          simp only at this
          omega
      dsimp only
      split
      · refine mkAmbiguity_allLeaves_of_ne_nil _ (by simpa using hmenu) ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter a ha
      · refine mkAmbiguity_allLeaves_of_ne_nil _ ?_ ?_
        · cases hm : G.menuAt pw.1.1 pw.1.2 with
          | nil => exact absurd hm hmenu
          | cons a l => simp
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter a (List.mem_of_mem_take ha)
      · split
        · rename_i hdec
          split
          · refine decision_allLeaves fun i => ?_
            split
            · rename_i a ha
              exact hafter a (List.mem_of_getElem? ha)
            · rename_i hnone
              exfalso
              have hi := i.isLt
              simp only [EventGameForm.isDecision, Bool.and_eq_true, decide_eq_true_eq] at hdec
              have h2 := hdec.2
              rw [List.getElem?_eq_none_iff] at hnone
              simp only [EventGameForm.menuAt, EventGameForm.label] at h2 hnone hi
              omega
          · rename_i hocc
            exfalso
            obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hmenu
            obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob x pw.1 hpre a ha).2
            have hmv : G.IsMove ⟨x, pw.1.1, pw.1.2, a, x'⟩ := ⟨hpre, ha, hx'⟩
            have hh' := isHistory_snoc G h x₀ _ hh hx.symm hmv
            refine hocc ((mem_occLabels G opened x₀ _).2
              ⟨_, hh', G.isHistory_length_le hG.rank_lt _ _ hh', ?_⟩)
            simp only [EventGameForm.decisionLabels, List.mem_map, List.mem_filter,
              List.mem_append, List.mem_singleton]
            exact ⟨_, ⟨Or.inr rfl, hdec⟩, rfl⟩
        · split
          · refine mkAmbiguity_allLeaves_of_ne_nil _ ?_ ?_
            · cases hm : G.menuAt pw.1.1 pw.1.2 with
              | nil => exact absurd hm hmenu
              | cons a l => simp
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨a, ha, rfl⟩ := ht
            exact hafter a (List.mem_of_mem_take ha)
          · obtain ⟨a₀, ha₀⟩ := exists_charges_of_mass (hπ.prob _ _ hmenu).2
            refine mkChance_allLeaves_of_ne_nil _
              (by simpa using normal_ne_nil_of_charges ha₀) ?_
            intro p hp
            simp only [List.mem_map] at hp
            obtain ⟨aw, haw, rfl⟩ := hp
            exact hafter aw.1 (hπ.onMenu _ _ _ (charges_of_mem_normal haw))

end Terminal

omit [IsStrictOrderedRing K] in
/-- every leaf of the view of a well-formed model under a profile that is a policy is a whole play.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `TreeViewTerminal`
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is `TreeViewTerminal G opened π x₀`. -/
theorem treeView_terminal (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : TreeViewTerminal G opened π x₀ := by
  intro hG hπ q h hq
  exact unfold_terminal G opened π hG hπ x₀ _ [] x₀ trivial rfl (le_refl _) q h hq

/-! #### No branch of probability zero -/

section Pos

omit [DecidableEq K] [DecidableEq X] in
/-- a weighted list without negative weights gives every point a weight `≥ 0`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the weights
* `α`: the points
* `[DecidableEq α]`: the equality test of points that `weight` needs
* `d`: the weighted list
* `hd`: the hypothesis that `d` has no negative weight
* `a`: the point

The result is `0 ≤ d.weight a`. -/
theorem weight_nonneg {α : Type} [DecidableEq α] {d : FinDist K α} (hd : d.NonNeg) (a : α) :
    0 ≤ d.weight a := by
  unfold FinDist.weight
  apply List.sum_nonneg
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  exact hd p (List.mem_filter.1 hp).1

omit [DecidableEq X] in
/-- the canonical form of non-negative weights lists positive weights only.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the ordered field of
  the weights and its equality test
* `α`: the points
* `[DecidableEq α]`: the equality test of points
* `d`: the weighted list
* `hd`: the hypothesis that `d` has no negative weight
* `p`: the entry, a point with its weight
* `hp`: the hypothesis that `p` is an entry of `d.normal`

The result is `0 < p.2`. -/
theorem pos_of_mem_normal {α : Type} [DecidableEq α] {d : FinDist K α} (hd : d.NonNeg)
    {p : α × K} (hp : p ∈ d.normal.entries) : 0 < p.2 := by
  simp only [FinDist.normal, List.mem_map, List.mem_dedup] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  exact lt_of_le_of_ne (weight_nonneg hd a)
    (Ne.symm ((FinDist.mem_support_iff_weight d hd a).1 (by convert ha)))

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkChance` keeps "no branch of probability zero" from the default and the subtrees.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the weights
* `d`: the default tree
* `hd`: the hypothesis `posB d = true`
* `l`: the list of (weight, subtree) pairs

With the unnamed hypothesis that every pair of `l` has a positive weight and a subtree with
`posB`, the result is `posB (mkChance d l) = true`. -/
theorem mkChance_posB {d : Responsibility.GTree Sg O K} (hd : posB d = true) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, 0 < p.1 ∧ posB p.2 = true) →
      posB (mkChance d l) = true
  | [], _ => hd
  | [p], h => (h p (by simp)).2
  | p :: q :: l, h => by
      simp only [mkChance, posB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      have key : ∀ i : Fin (l.length + 1 + 1),
          0 < ((p :: q :: l).getD i.val (0, d)).1 ∧
            posB ((p :: q :: l).getD i.val (0, d)).2 = true := by
        intro i
        have hi : i.val < (p :: q :: l).length := by simpa using i.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact h _ (List.getElem_mem hi)
      exact ⟨fun i _ => (key i).1, fun i _ => (key i).2⟩

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkAmbiguity` keeps "no branch of probability zero" from the default and the subtrees.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the weights
* `d`: the default tree
* `hd`: the hypothesis `posB d = true`
* `l`: the list of subtrees

With the unnamed hypothesis that every tree of `l` has `posB`, the result is
`posB (mkAmbiguity d l) = true`. -/
theorem mkAmbiguity_posB {d : Responsibility.GTree Sg O K} (hd : posB d = true) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, posB t = true) →
      posB (mkAmbiguity d l) = true
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      simp only [mkAmbiguity, posB, List.all_eq_true]
      intro i _
      rw [List.getD_eq_getElem?_getD]
      cases hx : (t :: u :: l)[i.val]? with
      | none => exact hd
      | some x => exact h x (List.mem_of_getElem? hx)

/-- the unfolding of a well-formed model under a policy has no branch of probability zero, for every
fuel, history and state.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`, `[DecidableEq X]`:
  the ordered field of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `occ`: the labels of the tree signature
* `n`: the fuel
* `h`: the history so far
* `x`: the current state

The result is `posB (unfold G opened π occ n h x) = true`. -/
theorem unfold_posB (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (hG : G.WF) (hπ : π.IsPolicy) (occ : List S.Label) :
    ∀ n h x, posB (unfold G opened π occ n h x) = true
  | 0, _, _ => rfl
  | n + 1, h, x => by
      have hd : posB (Sg := treeSig S occ) (K := K) (.outcome h) = true := rfl
      simp only [unfold]
      refine mkChance_posB hd _ ?_
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, hpw, rfl⟩ := hp
      have hpre := charges_of_mem_normal hpw
      have hafter : ∀ a ∈ G.menuAt pw.1.1 pw.1.2,
          posB (mkChance (.outcome h) <| (G.land pw.1.1 pw.1.2 a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π occ n (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1))
            = true := by
        intro a ha
        refine mkChance_posB hd _ ?_
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨xw, hxw, rfl⟩ := hp
        exact ⟨pos_of_mem_normal (hG.land_prob x pw.1 hpre a ha).1 hxw,
          unfold_posB G opened π hG hπ occ n _ _⟩
      refine ⟨pos_of_mem_normal (hG.pre_nonneg x) hpw, ?_⟩
      dsimp only
      split
      · refine mkAmbiguity_posB hd _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter a ha
      · refine mkAmbiguity_posB hd _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter a (List.mem_of_mem_take ha)
      · split
        · split
          · simp only [posB, List.all_eq_true]
            intro i _
            split
            · rename_i a ha
              exact hafter a (List.mem_of_getElem? ha)
            · exact hd
          · exact hd
        · split
          · refine mkAmbiguity_posB hd _ ?_
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨a, ha, rfl⟩ := ht
            exact hafter a (List.mem_of_mem_take ha)
          · refine mkChance_posB hd _ ?_
            intro p hp
            simp only [List.mem_map] at hp
            obtain ⟨aw, haw, rfl⟩ := hp
            exact ⟨pos_of_mem_normal (hπ.prob _ _ (hG.menu_ok x pw.1 hpre).1).1 haw,
              hafter aw.1 (hπ.onMenu _ _ _ (charges_of_mem_normal haw))⟩

end Pos

/-- the view of a well-formed model under a profile that is a policy has no branch of probability
zero.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`, `[DecidableEq X]`:
  the ordered field of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is `TreeViewPosProb G opened π x₀`. -/
theorem treeView_posProb (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : TreeViewPosProb G opened π x₀ :=
  fun hG hπ => unfold_posB G opened π hG hπ _ _ _ _

/-! #### Well-formedness of the view -/

section WFView

/-- every decision label of the tree satisfies `Q`.
Mathematically `∀ decision nodes v of t, Q(label(v))`.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes of `t`
* `Q`: the property of labels
* `t`: the tree whose labels are tested

The result is the proposition that every position `q` of `t` whose subtree is a decision node
with label `y` has `Q y`. -/
def AllLabels (Q : Sg.Y → Prop) (t : Responsibility.GTree Sg O K) : Prop :=
  ∀ (q : Responsibility.Path t) (y : Sg.Y), q.subtree.label? = some y → Q y

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `AllLabels` is monotone in the property.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `Q`, `Q'`: the weaker and the stronger property of labels
* `t`: the tree
* `h`: the hypothesis `AllLabels Q t`
* `hQ`: the hypothesis that `Q` implies `Q'`

The result is `AllLabels Q' t`. -/
theorem AllLabels.mono {Q Q' : Sg.Y → Prop} {t : Responsibility.GTree Sg O K}
    (h : AllLabels Q t) (hQ : ∀ y, Q y → Q' y) : AllLabels Q' t :=
  fun q y hq => hQ y (h q y hq)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- an outcome node has no labels, so it satisfies `AllLabels Q` for every `Q`.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `Q`: the property of labels
* `o`: the outcome of the node

The result is `AllLabels Q (.outcome o)`. -/
theorem allLabels_outcome {Q : Sg.Y → Prop} {o : O} :
    AllLabels (K := K) Q (.outcome o) := by
  intro q y hq
  cases q with
  | here => simp [Responsibility.GTree.label?] at hq
  | cons s q => cases s

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkChance` keeps `AllLabels Q` from the default and the subtrees.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`: the arithmetic of the weights
* `Q`: the property of labels
* `d`: the default tree
* `hd`: the hypothesis `AllLabels Q d`
* `l`: the list of (weight, subtree) pairs

With the unnamed hypothesis that every subtree of `l` satisfies `AllLabels Q`, the result is
`AllLabels Q (mkChance d l)`. -/
theorem mkChance_allLabels {Q : Sg.Y → Prop} {d : Responsibility.GTree Sg O K}
    (hd : AllLabels Q d) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, AllLabels Q p.2) →
      AllLabels Q (mkChance d l)
  | [], _ => hd
  | [p], h => h p (by simp)
  | p :: q :: l, h => by
      intro r y hr
      cases r with
      | here => simp [mkChance, Responsibility.GTree.label?] at hr
      | cons s r =>
          cases s with
          | chn i =>
              simp only [Responsibility.Step.target] at r
              have key : AllLabels Q ((p :: q :: l).getD i.val (0, d)).2 := by
                rw [List.getD_eq_getElem?_getD]
                cases hx : (p :: q :: l)[i.val]? with
                | none => exact hd
                | some x => exact h x (List.mem_of_getElem? hx)
              exact key r y hr

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkAmbiguity` keeps `AllLabels Q` from the default and the subtrees.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `Q`: the property of labels
* `d`: the default tree
* `hd`: the hypothesis `AllLabels Q d`
* `l`: the list of subtrees

With the unnamed hypothesis that every tree of `l` satisfies `AllLabels Q`, the result is
`AllLabels Q (mkAmbiguity d l)`. -/
theorem mkAmbiguity_allLabels {Q : Sg.Y → Prop} {d : Responsibility.GTree Sg O K}
    (hd : AllLabels Q d) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, AllLabels Q t) →
      AllLabels Q (mkAmbiguity d l)
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      intro r y hr
      cases r with
      | here => simp [mkAmbiguity, Responsibility.GTree.label?] at hr
      | cons s r =>
          cases s with
          | amb i =>
              simp only [Responsibility.Step.target] at r
              have key : AllLabels Q ((t :: u :: l).getD i.val d) := by
                rw [List.getD_eq_getElem?_getD]
                cases hx : (t :: u :: l)[i.val]? with
                | none => exact hd
                | some x => exact h x (List.mem_of_getElem? hx)
              exact key r y hr

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a decision node satisfies `AllLabels Q` if its label and all its successors do.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `Q`: the property of labels
* `y`: the label of the decision node
* `child`: the successors, one for each action of `y`
* `hy`: the hypothesis `Q y`
* `h`: the hypothesis that every successor `child a` satisfies `AllLabels Q`

The result is `AllLabels Q (.decision y child)`. -/
theorem decision_allLabels {Q : Sg.Y → Prop} {y : Sg.Y}
    {child : Sg.Act y → Responsibility.GTree Sg O K} (hy : Q y)
    (h : ∀ a, AllLabels Q (child a)) : AllLabels Q (.decision y child) := by
  intro r z hr
  cases r with
  | here =>
      simp only [Responsibility.Path.subtree_here, Responsibility.GTree.label?,
        Option.some.injEq] at hr
      exact hr ▸ hy
  | cons s r =>
      cases s with
      | dec a => exact h a r z hr

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a label that no position carries is counted zero times (the library proves the count
decomposition in `Results/TIsoBase.lean`, 21 modules; plan rule 28).

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `y`: the label
* `t`: the tree

With the unnamed hypothesis that no decision node of `t` has the label `y`
(`AllLabels (· ≠ y) t`), the result is `positionsWithLabel y t = []`. -/
theorem positionsWithLabel_eq_nil {y : Sg.Y} :
    ∀ t : Responsibility.GTree Sg O K, AllLabels (fun y' => y' ≠ y) t →
      Responsibility.positionsWithLabel y t = []
  | .outcome _, _ => rfl
  | .decision y' child, h => by
      have hy : y' ≠ y := h .here y' rfl
      simp only [Responsibility.positionsWithLabel, hy, ite_false, List.nil_append,
        List.flatMap_eq_nil_iff]
      intro a _
      rw [positionsWithLabel_eq_nil (child a) fun q z hq => h (.cons (.dec a) q) z hq]
      rfl
  | .ambiguity ι child, h => by
      simp only [Responsibility.positionsWithLabel, List.flatMap_eq_nil_iff]
      intro i _
      rw [positionsWithLabel_eq_nil (child i) fun q z hq => h (.cons (.amb i) q) z hq]
      rfl
  | .chance ι p child, h => by
      simp only [Responsibility.positionsWithLabel, List.flatMap_eq_nil_iff]
      intro i _
      rw [positionsWithLabel_eq_nil (child i) fun q z hq => h (.cons (.chn i) q) z hq]
      rfl

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkChance` builds a well-formed tree from well-formed parts and weights of a probability.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the weights
* `d`: the default tree
* `hd`: the hypothesis that `d` is well formed
* `l`: the list of (weight, subtree) pairs

With the unnamed hypotheses that every pair of `l` has a weight `≥ 0` and a well-formed subtree,
and that the weights sum to 1, the result is `(mkChance d l).WF`. -/
theorem mkChance_wf {d : Responsibility.GTree Sg O K} (hd : d.WF) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, 0 ≤ p.1 ∧ p.2.WF) →
      (l.map Prod.fst).sum = 1 → (mkChance d l).WF
  | [], _, _ => hd
  | [p], h, _ => (h p (by simp)).2
  | p :: q :: l, h, hs => by
      have key : ∀ i : Fin (l.length + 1 + 1),
          (p :: q :: l).getD i.val (0, d) = (p :: q :: l).get i := by
        intro i
        have hi : i.val < (p :: q :: l).length := i.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rfl
      simp only [mkChance, Responsibility.GTree.WF, Responsibility.GTree.wfB,
        Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Responsibility.Ix.elems]
      refine ⟨⟨fun i _ => ?_, ?_⟩, fun i _ => ?_⟩
      · rw [key]
        exact (h _ (List.get_mem _ _)).1
      · refine decide_eq_true (Eq.trans (congrArg List.sum ?_) hs)
        conv_rhs => rw [← List.map_get_finRange (p :: q :: l)]
        rw [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        rw [key]
      · rw [key]
        exact (h _ (List.get_mem _ _)).2

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkAmbiguity` builds a well-formed tree from well-formed parts.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order that `WF` reads
* `d`: the default tree
* `hd`: the hypothesis that `d` is well formed
* `l`: the list of subtrees

With the unnamed hypothesis that every tree of `l` is well formed, the result is
`(mkAmbiguity d l).WF`. -/
theorem mkAmbiguity_wf {d : Responsibility.GTree Sg O K} (hd : d.WF) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, t.WF) → (mkAmbiguity d l).WF
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      simp only [mkAmbiguity, Responsibility.GTree.WF, Responsibility.GTree.wfB,
        List.all_eq_true]
      intro i _
      rw [List.getD_eq_getElem?_getD]
      cases hx : (t :: u :: l)[i.val]? with
      | none => exact hd
      | some x => exact h x (List.mem_of_getElem? hx)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X] in
/-- the weights of the canonical form sum to the mass.

* `K`: the scalars
* `[Field K]`, `[DecidableEq K]`: the arithmetic and the equality test of the weights
* `α`: the points
* `[DecidableEq α]`: the equality test of points that the canonical form needs
* `d`: the weighted list

The result is `(d.normal.entries.map Prod.snd).sum = d.mass`. -/
theorem normal_sum {α : Type} [DecidableEq α] (d : FinDist K α) :
    (d.normal.entries.map Prod.snd).sum = d.mass := by
  show d.normal.mass = d.mass
  rw [← FinDist.mass_toFinsupp, FinDist.toFinsupp_normal, FinDist.mass_toFinsupp]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- the decision labels of a concatenation are the concatenation of the decision labels.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `G`: the event game form
* `opened`: the opened movers
* `h₁`, `h₂`: the first and the second part of the history

The result is `G.decisionLabels opened (h₁ ++ h₂) = G.decisionLabels opened h₁ ++
G.decisionLabels opened h₂`. -/
theorem decisionLabels_append (G : EventGameForm S X K) (opened : S.M → Bool)
    (h₁ h₂ : List (Move S X)) :
    G.decisionLabels opened (h₁ ++ h₂) =
      G.decisionLabels opened h₁ ++ G.decisionLabels opened h₂ := by
  simp [EventGameForm.decisionLabels]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a decision move puts its label in front of the decision labels.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `G`: the event game form
* `opened`: the opened movers
* `m`: the first move
* `h`: the rest of the history
* `hd`: the hypothesis that `m` is a decision move for `opened`

The result is `G.decisionLabels opened (m :: h) = G.labelOf m :: G.decisionLabels opened h`. -/
theorem decisionLabels_cons_of (G : EventGameForm S X K) (opened : S.M → Bool) (m : Move S X)
    (h : List (Move S X)) (hd : G.isDecision opened m.e m.y = true) :
    G.decisionLabels opened (m :: h) = G.labelOf m :: G.decisionLabels opened h := by
  simp [EventGameForm.decisionLabels, hd]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- a decision label of a history stays one when a move is put in front.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `G`: the event game form
* `opened`: the opened movers
* `m`: the move put in front
* `h`: the history
* `l`: the label
* `hl`: the hypothesis that `l` is a decision label of `h`

The result is `l ∈ G.decisionLabels opened (m :: h)`. -/
theorem mem_decisionLabels_cons (G : EventGameForm S X K) (opened : S.M → Bool) (m : Move S X)
    {h : List (Move S X)} {l : S.Label} (hl : l ∈ G.decisionLabels opened h) :
    l ∈ G.decisionLabels opened (m :: h) := by
  simp only [EventGameForm.decisionLabels, List.mem_map, List.mem_filter, List.mem_cons] at hl ⊢
  obtain ⟨m', ⟨hm', hd⟩, rfl⟩ := hl
  exact ⟨m', ⟨Or.inr hm', hd⟩, rfl⟩

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- `mkChance_wf` and `mkChance_allLabels` together.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the weights
* `Q`: the property of labels
* `d`: the default tree
* `hd`: the hypothesis that `d` is well formed and satisfies `AllLabels Q`
* `l`: the list of (weight, subtree) pairs
* `h`: the hypothesis that every pair of `l` has a weight `≥ 0` and a well-formed subtree that
  satisfies `AllLabels Q`
* `hs`: the hypothesis that the weights of `l` sum to 1

The result is `(mkChance d l).WF ∧ AllLabels Q (mkChance d l)`. -/
theorem mkChance_wfl {Q : Sg.Y → Prop} {d : Responsibility.GTree Sg O K}
    (hd : d.WF ∧ AllLabels Q d) (l : List (K × Responsibility.GTree Sg O K))
    (h : ∀ p ∈ l, 0 ≤ p.1 ∧ p.2.WF ∧ AllLabels Q p.2) (hs : (l.map Prod.fst).sum = 1) :
    (mkChance d l).WF ∧ AllLabels Q (mkChance d l) :=
  ⟨mkChance_wf hd.1 l (fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩) hs,
    mkChance_allLabels hd.2 l fun p hp => (h p hp).2.2⟩

/-- the label is a decision label of a history that extends `h`.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`: the arithmetic of the weights
* `G`: the finite model
* `opened`: the opened movers
* `x₀`: the start state
* `occ`: the labels of the tree signature
* `h`: the history so far
* `l`: the label of the tree signature `treeSig S occ`

The result is the proposition `∃ h', G.IsHistory x₀ (h ++ h') ∧ l.1 ∈ G.decisionLabels opened
h'`. -/
def ViewLabel (G : EventGameForm S X K) (opened : S.M → Bool) (x₀ : X) (occ : List S.Label)
    (h : List (Move S X)) (l : (treeSig S occ).Y) : Prop :=
  ∃ h', G.IsHistory x₀ (h ++ h') ∧ l.1 ∈ G.decisionLabels opened h'

/-- the unfolding from a history is well formed, and its labels are decision labels of extensions of
that history.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`, `[DecidableEq X]`:
  the ordered field of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `x₀`: the start state
* `hna`: the label condition: no label recurs among the decision moves of the opened players along a
  history from `x₀`
* `n`: the fuel
* `h`: the history so far
* `x`: the current state

With the unnamed hypotheses `G.IsHistory x₀ h` and `endState x₀ h = x`, the result is that
`unfold G opened π (occLabels G opened x₀) n h x` is well formed and satisfies
`AllLabels (ViewLabel G opened x₀ (occLabels G opened x₀) h)`. -/
theorem unfold_wf (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X) (hna : G.NoAbsentMindedness opened x₀) :
    ∀ n h x, G.IsHistory x₀ h → EventGameForm.endState x₀ h = x →
      (unfold G opened π (occLabels G opened x₀) n h x).WF ∧
        AllLabels (ViewLabel G opened x₀ (occLabels G opened x₀) h)
          (unfold G opened π (occLabels G opened x₀) n h x)
  | 0, _, _, _, _ => ⟨rfl, allLabels_outcome⟩
  | n + 1, h, x, hh, hx => by
      have hd : (Responsibility.GTree.outcome h :
          Responsibility.GTree (treeSig S (occLabels G opened x₀)) (List (Move S X)) K).WF ∧
          AllLabels (ViewLabel G opened x₀ (occLabels G opened x₀) h)
            (Responsibility.GTree.outcome h :
              Responsibility.GTree (treeSig S (occLabels G opened x₀)) (List (Move S X)) K) :=
        ⟨rfl, allLabels_outcome⟩
      simp only [unfold]
      by_cases ht : G.isTerminal x = true
      · have hnil : (G.pre x).normal.entries = [] := by
          have : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
          simp [FinDist.normal, FinDist.support, this]
        rw [hnil]
        exact hd
      have hmass : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left ht
      refine mkChance_wfl hd _ ?_ (by rw [List.map_map]; exact (normal_sum _).trans hmass)
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, hpw, rfl⟩ := hp
      have hpre := charges_of_mem_normal hpw
      have hmenu := (hG.menu_ok x pw.1 hpre).1
      have hafter : ∀ a ∈ G.menuAt pw.1.1 pw.1.2,
          (mkChance (.outcome h) <| (G.land pw.1.1 pw.1.2 a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π (occLabels G opened x₀) n
                (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1)).WF ∧
            AllLabels (fun (l : (treeSig S (occLabels G opened x₀)).Y) =>
                ∃ x' h'', G.IsHistory x₀ (h ++ ⟨x, pw.1.1, pw.1.2, a, x'⟩ :: h'') ∧
                  l.1 ∈ G.decisionLabels opened h'')
              (mkChance (.outcome h) <| (G.land pw.1.1 pw.1.2 a).normal.entries.map fun xw =>
                (xw.2, unfold G opened π (occLabels G opened x₀) n
                  (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1)) := by
        intro a ha
        have hprob := hG.land_prob x pw.1 hpre a ha
        have hrec : ∀ xw ∈ (G.land pw.1.1 pw.1.2 a).normal.entries,
            (unfold G opened π (occLabels G opened x₀) n
                (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1).WF ∧
              AllLabels (ViewLabel G opened x₀ (occLabels G opened x₀)
                  (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]))
                (unfold G opened π (occLabels G opened x₀) n
                  (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1) := by
          intro xw hxw
          refine unfold_wf G opened π hG hπ x₀ hna n _ _ ?_ ?_
          · exact isHistory_snoc G h x₀ _ hh hx.symm ⟨hpre, ha, charges_of_mem_normal hxw⟩
          · simp [EventGameForm.endState]
        refine ⟨mkChance_wf hd.1 _ ?_ ?_, mkChance_allLabels allLabels_outcome _ ?_⟩
        · intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨xw, hxw, rfl⟩ := hp
          exact ⟨(pos_of_mem_normal hprob.1 hxw).le, (hrec xw hxw).1⟩
        · rw [List.map_map]
          exact (normal_sum _).trans hprob.2
        · intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨xw, hxw, rfl⟩ := hp
          refine (hrec xw hxw).2.mono ?_
          rintro l ⟨h'', hh'', hl⟩
          exact ⟨xw.1, h'', by simpa using hh'', hl⟩
      have hafterQ : ∀ a ∈ G.menuAt pw.1.1 pw.1.2,
          AllLabels (ViewLabel G opened x₀ (occLabels G opened x₀) h)
            (mkChance (.outcome h) <| (G.land pw.1.1 pw.1.2 a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π (occLabels G opened x₀) n
                (h ++ [⟨x, pw.1.1, pw.1.2, a, xw.1⟩]) xw.1)) := by
        intro a ha
        refine (hafter a ha).2.mono ?_
        rintro l ⟨x', h'', hh'', hl⟩
        exact ⟨_ :: h'', hh'', mem_decisionLabels_cons G opened _ hl⟩
      refine ⟨(pos_of_mem_normal (hG.pre_nonneg x) hpw).le, ?_⟩
      dsimp only
      split
      · refine ⟨mkAmbiguity_wf hd.1 _ ?_, mkAmbiguity_allLabels hd.2 _ ?_⟩
        · intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (hafter a ha).1
        · intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact hafterQ a ha
      · refine ⟨mkAmbiguity_wf hd.1 _ ?_, mkAmbiguity_allLabels hd.2 _ ?_⟩
        · intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (hafter a (List.mem_of_mem_take ha)).1
        · intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact hafterQ a (List.mem_of_mem_take ha)
      · split
        · rename_i hdec
          split
          · rename_i hocc
            refine ⟨?_, decision_allLabels ?_ fun i => ?_⟩
            · simp only [Responsibility.GTree.WF, Responsibility.GTree.wfB, Bool.and_eq_true,
                List.all_eq_true, decide_eq_true_eq]
              refine ⟨fun i _ => ?_, fun i _ => ?_⟩
              · split
                · rename_i a ha
                  refine congrArg List.length (positionsWithLabel_eq_nil _
                    ((hafter a (List.mem_of_getElem? ha)).2.mono ?_))
                  rintro l ⟨x', h'', hh'', hl⟩ rfl
                  have hnd := hna _ hh''
                  rw [decisionLabels_append, decisionLabels_cons_of G opened _ _ hdec] at hnd
                  exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 hl
                · rfl
              · split
                · rename_i a ha
                  exact (hafter a (List.mem_of_getElem? ha)).1
                · rfl
            · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hmenu
              obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob x pw.1 hpre a ha).2
              have hmv : G.IsMove ⟨x, pw.1.1, pw.1.2, a, x'⟩ := ⟨hpre, ha, hx'⟩
              refine ⟨[⟨x, pw.1.1, pw.1.2, a, x'⟩], isHistory_snoc G h x₀ _ hh hx.symm hmv, ?_⟩
              rw [decisionLabels_cons_of G opened _ _ hdec]
              exact List.mem_cons_self
            · split
              · rename_i a ha
                exact hafterQ a (List.mem_of_getElem? ha)
              · exact hd.2
          · exact hd
        · split
          · refine ⟨mkAmbiguity_wf hd.1 _ ?_, mkAmbiguity_allLabels hd.2 _ ?_⟩
            · intro t ht
              simp only [List.mem_map] at ht
              obtain ⟨a, ha, rfl⟩ := ht
              exact (hafter a (List.mem_of_mem_take ha)).1
            · intro t ht
              simp only [List.mem_map] at ht
              obtain ⟨a, ha, rfl⟩ := ht
              exact hafterQ a (List.mem_of_mem_take ha)
          · have hprob := hπ.prob _ _ hmenu
            refine ⟨mkChance_wf hd.1 _ ?_ ?_, mkChance_allLabels hd.2 _ ?_⟩
            · intro p hp
              simp only [List.mem_map] at hp
              obtain ⟨aw, haw, rfl⟩ := hp
              exact ⟨(pos_of_mem_normal hprob.1 haw).le,
                (hafter aw.1 (hπ.onMenu _ _ _ (charges_of_mem_normal haw))).1⟩
            · rw [List.map_map]
              exact (normal_sum _).trans hprob.2
            · intro p hp
              simp only [List.mem_map] at hp
              obtain ⟨aw, haw, rfl⟩ := hp
              exact hafterQ aw.1 (hπ.onMenu _ _ _ (charges_of_mem_normal haw))

end WFView

/-- **the view of a well-formed model under a profile that is a policy is a well-formed tree**, if
no label
recurs along a history among the decision moves of the opened players (question D8).

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`, `[DecidableEq X]`:
  the ordered field of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is `TreeViewWF G opened π x₀`. -/
theorem treeView_wf (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    TreeViewWF G opened π x₀ :=
  fun hG hπ hna => (unfold_wf G opened π hG hπ x₀ hna _ [] x₀ trivial rfl).1

end Unfold

/-! ### The view of the toy model, evaluated by the kernel -/

namespace Toy

open SafeAgents.Toy

/-- the opened movers: both players (the ambiguity agent always gives ambiguity nodes).
The result is the indicator on the movers `Mv` (its unnamed argument is the mover): true at `h`
and `r`. -/
def opened : Mv → Bool := fun i => decide (i = Mv.h) || decide (i = Mv.r)

/-- only the human opened; the robot is closed by its policy in `prof`.
The result is the indicator on the movers `Mv` (its unnamed argument is the mover): true at `h`
only. -/
def openedH : Mv → Bool := fun i => decide (i = Mv.h)

/-- the labels of the view: the robot's label at `s1` and the single human label.
It states `occLabels game opened .s0 = [(.eR, .s1), (.eH, .sL)]`, by kernel evaluation.  It has
no parameters. -/
theorem toy_occLabels : occLabels game opened .s0 = [(.eR, .s1), (.eH, .sL)] := by
  decide +kernel

/-- the view of the toy model is well formed in the library's sense (by the kernel).
It states `(treeView game opened prof .s0).WF`.  It has no parameters. -/
theorem toy_treeView_wf : (treeView game opened prof .s0).WF := by decide +kernel

/-- the same as an instance of `treeView_wf`; the label condition for the opened players is
checked by the kernel.
It has no parameters. -/
theorem toy_treeView_wf_inst : (treeView game opened prof .s0).WF :=
  treeView_wf game opened prof .s0 game_wf prof_isPolicy
    ((game.noAbsentMindednessB_iff game_wf.rank_lt opened .s0).1 (by decide +kernel))

/-- 18 leaves: two selections of the ambiguity agent times nine histories.
It states that the positions `q` of the view with `q.outcome?.isSome` are 18, by kernel
evaluation.  It has no parameters. -/
theorem toy_treeView_leaves :
    ((allPos (treeView game opened prof .s0)).filter fun q =>
      (Responsibility.Path.outcome? q).isSome).length = 18 := by
  decide +kernel

/-- every leaf is a history of the game form (by the kernel, through `mem_histories`).

* `q`: the position of the view, with the unnamed hypothesis that it is listed by `allPos`

The statement goes on with the outcome `h` at `q`, a list of moves, and the unnamed hypothesis
`q.outcome? = some h`; the result is `game.IsHistory .s0 h`. -/
theorem toy_treeView_leaves_hist :
    ∀ q ∈ allPos (treeView game opened prof .s0), ∀ h, q.outcome? = some h →
      game.IsHistory .s0 h := by
  have hb : ((allPos (treeView game opened prof .s0)).all fun q =>
      match q.outcome? with
      | some h => decide (h ∈ game.histories (game.rank .s0) .s0)
      | none => true) = true := by decide +kernel
  intro q hq h hh
  have hq' := List.all_eq_true.1 hb q hq
  rw [hh] at hq'
  exact ((game.mem_histories _ _ h).1 (of_decide_eq_true hq')).1

/-- the view has no unary node and no branch of probability zero (by the kernel).
It states `noUnaryB = true` and `posB = true` for the view, by kernel evaluation.  It has no
parameters. -/
theorem toy_treeView_noUnary_posProb :
    (treeView game opened prof .s0).noUnaryB = true ∧
      posB (treeView game opened prof .s0) = true := by
  decide +kernel

end Toy

end SafeAgents.Resp
