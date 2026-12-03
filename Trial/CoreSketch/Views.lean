import SafeAgents.Examples.Toy

/-!
# Type-level sketches: the tree view and the GameTheory bridge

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

See the end of the file: the data that a bridge into `GameTheory.Protocol.ExecutionProtocol` and
`InformationModel` maps, as definitions over the core; the bridge theorems themselves are for
real scalars and need `PMF`, outside the core.
-/

namespace SafeAgents

/-! ### A structural copy of the target types -/

namespace TreeTarget

/-- copy of `Responsibility.Ix`: shapes of finite non-empty index types -/
inductive Ix : Type
  | fin (n : ℕ)
  | sum (a b : Ix)
  | opt (a : Ix)
  deriving DecidableEq

/-- copy of `Responsibility.Ix.T` -/
abbrev Ix.T : Ix → Type
  | .fin n => Fin (n + 1)
  | .sum a b => a.T ⊕ b.T
  | .opt a => Option a.T

/-- copy of `Responsibility.Ix.elems` -/
def Ix.elems : (a : Ix) → List a.T
  | .fin n => List.finRange (n + 1)
  | .sum a b => a.elems.map Sum.inl ++ b.elems.map Sum.inr
  | .opt a => none :: a.elems.map some

/-- copy of `Responsibility.Sig` -/
structure Sig where
  Y : Type
  [instDecEqY : DecidableEq Y]
  ys : List Y
  mem_ys : ∀ y, y ∈ ys
  act : Y → Ix

attribute [instance] Sig.instDecEqY

/-- copy of `Responsibility.Sig.Act` -/
abbrev Sig.Act (S : Sig) (y : S.Y) : Type := (S.act y).T

/-- copy of `Responsibility.GTree` -/
inductive GTree (S : Sig) (O : Type) (K : Type) : Type
  | outcome (o : O) : GTree S O K
  | decision (y : S.Y) (child : S.Act y → GTree S O K) : GTree S O K
  | ambiguity (ι : Ix) (child : ι.T → GTree S O K) : GTree S O K
  | chance (ι : Ix) (p : ι.T → K) (child : ι.T → GTree S O K) : GTree S O K

variable {S : Sig} {O K : Type}

/-- the number of decision nodes with label `y`.  The library defines
`Responsibility.GTree.countLabel` as the length of `positionsWithLabel`; this direct recursion is
meant to give the same number (not checked against the library). -/
def GTree.countLabel (y : S.Y) : GTree S O K → ℕ
  | .outcome _ => 0
  | .decision y' child =>
      (if y' = y then 1 else 0) + ((S.act y').elems.map fun a => (child a).countLabel y).sum
  | .ambiguity ι child => (ι.elems.map fun i => (child i).countLabel y).sum
  | .chance ι _ child => (ι.elems.map fun i => (child i).countLabel y).sum

/-- copy of `Responsibility.GTree.wfB`: probabilities are non-negative and sum to one, and no
label recurs below itself -/
def GTree.wfB [Field K] [LinearOrder K] : GTree S O K → Bool
  | .outcome _ => true
  | .decision y child =>
      ((S.act y).elems.all fun a => decide ((child a).countLabel y = 0)) &&
        (S.act y).elems.all fun a => (child a).wfB
  | .ambiguity ι child => ι.elems.all fun i => (child i).wfB
  | .chance ι p child =>
      (ι.elems.all fun i => decide (0 ≤ p i)) && decide ((ι.elems.map p).sum = 1) &&
        ι.elems.all fun i => (child i).wfB

/-- the outcomes at the leaves, in order -/
def GTree.leaves : GTree S O K → List O
  | .outcome o => [o]
  | .decision y child => (S.act y).elems.flatMap fun a => (child a).leaves
  | .ambiguity ι child => ι.elems.flatMap fun i => (child i).leaves
  | .chance ι _ child => ι.elems.flatMap fun i => (child i).leaves

/-- a chance node over a list of weighted subtrees; no node for a single successor; `d` if the
list is empty -/
def mkChance [Zero K] (d : GTree S O K) : List (K × GTree S O K) → GTree S O K
  | [] => d
  | [p] => p.2
  | p :: q :: l =>
      .chance (.fin (l.length + 1)) (fun i => ((p :: q :: l).getD i.val (0, d)).1)
        fun i => ((p :: q :: l).getD i.val (0, d)).2

/-- an ambiguity node over a list of subtrees; no node for a single successor -/
def mkAmbiguity (d : GTree S O K) : List (GTree S O K) → GTree S O K
  | [] => d
  | [t] => t
  | t :: u :: l => .ambiguity (.fin (l.length + 1)) fun i => (t :: u :: l).getD i.val d

end TreeTarget

namespace EventGameForm

open TreeTarget

variable {S : GameSig} {X Rate K : Type} (G : EventGameForm S X Rate K)

/-- the labels of decision nodes (`EventGameForm.isDecision`: an opened player with a real choice)
that occur on histories from `x₀`, each once, in the order of `List.dedup` (which keeps the last
occurrence): the list `Sig.ys` of the view -/
def occLabels [Zero K] [DecidableEq K] (opened : S.M → Bool) (x₀ : X) : List S.Label :=
  ((G.histories (G.rank x₀) x₀).flatMap fun h => G.decisionLabels opened h).dedup

/-- the signature of the view: the occurring labels, with the action shape given by the menu -/
def treeSig (S : GameSig) (occ : List S.Label) : TreeTarget.Sig where
  Y := {l : S.Label // l ∈ occ}
  ys := occ.attach
  mem_ys := fun y => List.mem_attach occ y
  act := fun l => .fin ((S.menu l.1.1 l.1.2).length - 1)

/-- the owner map of the view (`Responsibility.OwnerMap`): the agent of a label -/
def treeOwner (S : GameSig) (occ : List S.Label) : (treeSig S occ).Y → S.M :=
  fun l => S.owner l.1.1

/-- The unfolding with fuel `n`.  Outcomes are the histories (so undesired events can refer to
actions, C30).  One move unfolds into: a chance node over the supported draws `(e, y)`; then a
decision node (opened player), an ambiguity node (ambiguity agent), a chance node over the policy
(closed player) or nothing (chance, forced move); then a chance node over the supported landing
states. -/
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
others give a tree over the signature of the occurring labels. -/
def treeView [Field K] [DecidableEq K] [DecidableEq X] (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) :
    GTree (treeSig S (G.occLabels opened x₀)) (List (Move S X)) K :=
  G.unfold opened π (G.occLabels opened x₀) (G.rank x₀) [] x₀

/-- **Well-formedness of the view** (statement, not proved).  Hypotheses: the game form is
well-formed, the profile is legal, and no absent-mindedness of the opened players holds from the
start state.  Perfect recall is not needed.  The order must fit the field operations
(`IsStrictOrderedRing`): with an arbitrary `LinearOrder` on `ℚ` the statement is false (Stage 0
check: an order that swaps `2` and `-1`). -/
def TreeViewWF [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X] (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : Prop :=
  G.WF → π.Legal → G.NoAbsentMindedness opened x₀ → (G.treeView opened π x₀).wfB = true

/-- **Every leaf of the view is a history** from the start state (statement, not proved). -/
def TreeViewLeaves [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X] (opened : S.M → Bool)
    (π : Profile S K) (x₀ : X) : Prop :=
  G.WF → π.Legal → ∀ h ∈ (G.treeView opened π x₀).leaves, G.IsHistory x₀ h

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
  1/2 and the per-history minimum 0); the condition for equality is open (plan question B6).
* likelihood: for `ε : List (Move S X) → Prop` decidable,
  `Responsibility.like ag Grp ε σ τ (treeView …) r
     = ((G.pathLawFrom π' x₀).filter ε).mass`
  where `π'` is `π` updated by the pure policies of `σ`, `τ` and the resolution `r` (needs C7).
* reach probability of a node (C27): the product of the chance weights on the path to it, equal
  to `EventGameForm.prefixMass` (the mass of the histories with that prefix under `pathLawFrom`);
  the product form is `EventGameForm.pathWeight`, and `EventGameForm.PrefixWeightAgrees` is the
  statement that relates them (`Game.lean`; not proved).
-/

end EventGameForm

/-! ### The view of the toy model, evaluated by the kernel -/

namespace Toy

/-- the opened movers: both players (the ambiguity agent is always an ambiguity node) -/
def opened : Mv → Bool := fun i => decide (i = Mv.h) || decide (i = Mv.r)

/-- the labels of the view: the robot's label at `s1` and the single human label -/
theorem toy_occLabels : game.occLabels opened .s0 = [(.eR, .s1), (.eH, .sL)] := by
  decide +kernel

/-- the view of the toy model is well-formed in the sense of the target library -/
theorem toy_treeView_wfB : (game.treeView opened prof .s0).wfB = true := by decide +kernel

/-- it has 18 leaves: two selections of the ambiguity agent times nine histories -/
theorem toy_treeView_leaves : (game.treeView opened prof .s0).leaves.length = 18 := by
  decide +kernel

/-- every leaf is a history of the game form: the proposition `TreeViewLeaves` for the toy,
through `mem_histories` -/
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

variable {S : GameSig} {X Rate K V α : Type} [Field K] [LinearOrder K] [AddCommGroup V]
  [Module K V]

/-- the weighted Minkowski sum over the listed points of non-zero weight -/
def FinDist.setSum (d : FinDist K α) (f : α → Set V) : Set V :=
  ((d.entries.filter fun p => p.2 ≠ 0).map fun p => p.2 • f p.1).sum

theorem FinDist.setSum_congr (d : FinDist K α) (f g : α → Set V)
    (h : ∀ a, d.Charges a → f a = g a) : d.setSum f = d.setSum g := by
  unfold FinDist.setSum
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  rw [h p.1 ⟨p.2, hp1, by simpa using hp2⟩]

/-- the set-valued staged recursion with contribution `cm` per move -/
def EventGameForm.hullStaged (G : EventGameForm S X Rate K) (free : S.M → Bool) (π : Profile S K)
    (cm : Move S X → V) : EventGameForm.Staged G (Set V) (Set V) (Set V) where
  draw x q := (G.pre x).setSum fun p => q p.1 p.2
  act _ e y q :=
    if free (S.owner e) then convexHull K (⋃ a ∈ G.menuAt e y, q a)
    else (π e (G.infoAt e y)).setSum q
  land x e y a v := (G.land e y a).setSum fun x' => {cm ⟨x, e, y, a, x'⟩} + v x'

/-- every stage reads its argument on the support only, if the profile charges menu actions
only; so the defining equation `Staged.value_eq` applies -/
theorem EventGameForm.hullStaged_local (G : EventGameForm S X Rate K) (free : S.M → Bool)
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

/-! ### The data a GameTheory bridge maps (F12)

Target: `GameTheory.Protocol.ExecutionProtocol ι` (`Protocol/Execution.lean`: `State`, `Action :
ι → Type`, `init`, `active : State → ι → Prop`, `available : State → (i : ι) → Set (Action i)`,
`terminal`, `step : State → legal joint action → PMF State`, `progress`) and
`InformationModel` (`Protocol/Information.lean`: observations per agent, `menu`, `menu_adequate`).

The bridge is rooted (C4), for `K = ℝ`, and outside the core.  The definitions below are the
core-side data; each is computable and needs no cast. -/

namespace EventGameForm

variable {S : GameSig} {X Rate K : Type} (G : EventGameForm S X Rate K)

/-- protocol states: a state `x` before the draw, or a pending move `(x, e, y)` after it -/
abbrev GTState (S : GameSig) (X : Type) : Type := X ⊕ (X × S.E × X)

/-- `active`: at a pending move its owner is active if it is a player or the ambiguity agent;
before a draw and at chance moves nobody is active (a chance state of the protocol) -/
def gtActive : GTState S X → S.M → Prop
  | .inl _, _ => False
  | .inr (_, e, _), i => i = S.owner e ∧ S.kind i ≠ Kind.chance

/-- `available`: the menu, as a set, for the owner; the action type is `fun _ => S.A` -/
def gtAvailable : GTState S X → S.M → Set S.A
  | .inl _, _ => ∅
  | .inr (_, e, y), i => {a | i = S.owner e ∧ a ∈ G.menuAt e y}

/-- `terminal` -/
def gtTerminal : GTState S X → Prop
  | .inl x => G.isTerminal x = true
  | .inr _ => False

/-- `step` before the draw: the undiscounted pre-event kernel, landing on pending moves -/
def gtStepDraw (x : X) : FinDist K (GTState S X) :=
  (G.pre x).map fun p => .inr (x, p.1, p.2)

/-- `step` at a pending move with action `a`: the landing kernel -/
def gtStepLand (e : S.E) (y : X) (a : S.A) : FinDist K (GTState S X) :=
  (G.land e y a).map .inl

/-- the observation of agent `i` in a protocol state (for `InformationModel`): its information
state, together with the event type when `i` is the owner of a pending move, so that the
observation fixes the menu (`menu_adequate` holds by construction, C1) -/
def gtObserve (i : S.M) : GTState S X → S.B × Option S.E
  | .inl x => (G.info i x, none)
  | .inr (_, e, y) => (G.info i y, if S.owner e = i then some e else none)

/-
Bridge theorems (real scalars, not stated here because `PMF` and GameTheory are not imported):

* B1 is compiled in `Design/Bridges.lean`: `Meas.toStdSimplex`, `FinDist.toStdSimplex`
  (any ordered semiring) and `Meas.toPMF` (weights in `ℝ≥0`); the link to
  `GameTheory.Math.Probability.PMF.ofSimplex` is not written.
* B2 `toExecution G x₀ : ExecutionProtocol S.M` from the data above; `progress` from `WF`
  (`menu_ok`, `land_prob`, `pre_mass`); well-founded play from `RankLaw` with the rank
  `2 * rank x` before a draw and `2 * rank x − 1` at a pending move of source `x`.
* B3 the `PMF` of `pathLawFrom` equals the run of the protocol under the chooser of the profile.
* Discounted metrics have no `PMF` image; they are bridged through per-step weights `disc`.
-/

end EventGameForm

end SafeAgents
