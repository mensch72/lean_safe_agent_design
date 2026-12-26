import SafeAgents.Resp.UnfoldClosed

/-!
# The resolution of the unfolded tree that belongs to a resolution per history (task 4.1)

A scenario of the responsibility library consists of a profile of the other players and a
resolution `Res t` of the ambiguity of the tree `t`: one successor chosen at every ambiguity
node.  The closed model of `SafeAgents/Resp/UnfoldClosed.lean` reads a resolution `ρ : HistRes S X`
per history.  This file states the correspondence of the two explicitly:

* `unfoldNode`, `unfoldAfter`, `unfold_succ`: the parts of one move of the unfolding, under names;
* `resChance`, `resAmb`, `resDec`, `resKind`, `resIte`, `resDite`: resolutions of contracted
  nodes, of decision nodes and of trees given by cases;
* `treeRes ρ`: **the tree's resolution that belongs to `ρ`**: at the ambiguity node of the draw
  `(e, y)` after the moves `h'` it chooses the successor at the position `ρ h' e y` of the menu.

The likelihoods are compared in `SafeAgents/Resp/UnfoldLike.lean`.
-/

namespace SafeAgents.Resp

section Combinators

variable {K : Type} {Sg : Responsibility.Sig} {O α : Type}

/-- the resolution of the tree at the position `i` of a list of (weight, subtree) pairs.

* `K`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `[Zero K]`: the weight 0 of the default pair
* `d`, `rd`: the default tree and its resolution
* `f`: the pair of an entry
* `g`: a resolution of the subtree of every entry
* `xs`: the list
* `i`: a position in the list

Applied to the list `xs` and the position `i` (the unnamed arguments), the result is `g xs[i]`,
or `rd` if `xs` has no position `i`. -/
def resGet [Zero K] {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → K × Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a).2) :
    (xs : List α) → (i : ℕ) → Responsibility.Res ((xs.map f).getD i (0, d)).2
  | [], _ => rd
  | a :: _, 0 => g a
  | _ :: l, i + 1 => resGet rd g l i

/-- the resolution of the tree at the position `i` of a list of trees.

* `K`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `d`, `rd`: the default tree and its resolution
* `f`: the tree of an entry
* `g`: a resolution of the tree of every entry
* `xs`: the list
* `i`: a position in the list

Applied to the list `xs` and the position `i` (the unnamed arguments), the result is `g xs[i]`,
or `rd` if `xs` has no position `i`. -/
def resGetA {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a)) :
    (xs : List α) → (i : ℕ) → Responsibility.Res ((xs.map f).getD i d)
  | [], _ => rd
  | a :: _, 0 => g a
  | _ :: l, i + 1 => resGetA rd g l i

/-- the resolution of a contracted chance node from resolutions of its subtrees.

* `K`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `[Zero K]`: the weight 0 of the default pair
* `d`, `rd`: the default tree and its resolution
* `f`: the pair (weight, subtree) of an entry
* `g`: a resolution of the subtree of every entry
* `xs`: the list

Applied to a list `xs` (the unnamed argument), the result is the resolution of
`mkChance d (xs.map f)` that is `g a` on the subtree of every entry `a`. -/
def resChance [Zero K] {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → K × Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a).2) :
    (xs : List α) → Responsibility.Res (mkChance d (xs.map f))
  | [] => rd
  | [a] => g a
  | a :: b :: l => fun i => resGet rd g (a :: b :: l) i.val

/-- the resolution of a contracted ambiguity node from a position and resolutions of its
subtrees.

* `K`, `Sg`, `O`, `α`: the scalars, the tree signature, the outcomes, the entries
* `d`, `rd`: the default tree and its resolution
* `f`: the subtree of an entry
* `g`: a resolution of the subtree of every entry
* `k`: the position of the chosen successor, cut off at the last one
* `xs`: the list

Applied to a list `xs` (the unnamed argument), the result is the resolution of
`mkAmbiguity d (xs.map f)` that chooses the successor at the position `k` and is `g a` on the
subtree of every entry `a`. -/
def resAmb {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a)) (k : ℕ) :
    (xs : List α) → Responsibility.Res (mkAmbiguity d (xs.map f))
  | [] => rd
  | [a] => g a
  | a :: b :: l =>
      (⟨min k ((l.map f).length + 1), by omega⟩, fun i => resGetA rd g (a :: b :: l) i.val)

/-- the resolution of a tree given by cases on the kind of the mover.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `A`, `B`, `C`: the trees for the ambiguity agent, for chance and for a player
* `ra`, `rb`, `rc`: their resolutions
* `k`: the kind of the mover

Applied to a kind (the unnamed argument), the result is the resolution of the tree of that
kind. -/
def resKind {A B C : Responsibility.GTree Sg O K} (ra : Responsibility.Res A)
    (rb : Responsibility.Res B) (rc : Responsibility.Res C) :
    (k : Kind) → Responsibility.Res (match k with
      | .ambiguity => A
      | .chance => B
      | .player => C)
  | .ambiguity => ra
  | .chance => rb
  | .player => rc

/-- the resolution of a tree given by an alternative.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `c`: the condition
* `[inst : Decidable c]`: its decision
* `A`, `B`: the two trees
* `ra`, `rb`: their resolutions

The result is a resolution of `if c then A else B`. -/
def resIte {c : Prop} [inst : Decidable c] {A B : Responsibility.GTree Sg O K}
    (ra : Responsibility.Res A) (rb : Responsibility.Res B) :
    Responsibility.Res (if c then A else B) :=
  match inst with
  | .isTrue _ => ra
  | .isFalse _ => rb

/-- the resolution of a tree given by an alternative whose first tree reads the condition.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `c`: the condition
* `[inst : Decidable c]`: its decision
* `A`, `B`: the two trees
* `ra`, `rb`: their resolutions

The result is a resolution of `if h : c then A h else B`. -/
def resDite {c : Prop} [inst : Decidable c] {A : c → Responsibility.GTree Sg O K}
    {B : Responsibility.GTree Sg O K} (ra : (h : c) → Responsibility.Res (A h))
    (rb : Responsibility.Res B) :
    Responsibility.Res (if h : c then A h else B) :=
  match inst with
  | .isTrue h => ra h
  | .isFalse _ => rb

/-- the resolution of the tree of an optional action.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `S`: the signature of the model, whose actions are the entries
* `d`, `rd`: the default tree and its resolution
* `f`: the tree of an action
* `g`: a resolution of the tree of every action
* `o`: an optional action

Applied to an optional action (the unnamed argument), the result is `g a` for `some a` and `rd`
for `none`. -/
def resOpt {S : GameSig} {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : S.A → Responsibility.GTree Sg O K} (g : (a : S.A) → Responsibility.Res (f a)) :
    (o : Option S.A) → Responsibility.Res (match o with
      | some a => f a
      | none => d)
  | some a => g a
  | none => rd

/-- the resolution of a decision node whose successors are given by optional actions.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `S`: the signature of the model, whose actions are the entries
* `d`, `rd`: the default tree and its resolution
* `f`: the tree of an action
* `g`: a resolution of the tree of every action
* `y`: the label of the node
* `o`: the action of the model for every action `i` of the node

The result is the resolution of the decision node that is `resOpt rd g (o i)` below the action
`i`. -/
def resDec {S : GameSig} {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : S.A → Responsibility.GTree Sg O K} (g : (a : S.A) → Responsibility.Res (f a))
    (y : Sg.Y) (o : Sg.Act y → Option S.A) :
    Responsibility.Res (.decision y fun i => match o i with
      | some a => f a
      | none => d) :=
  fun i => resOpt rd g (o i)

end Combinators

section TreeRes

variable {S : GameSig} {X K : Type} [Field K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)

/-- the part of the unfolding after the action `a` at the draw `(e, y)`: the (contracted) chance
node over the landing states.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`: the fuel left after the move
* `h`, `x`: the history before the move and the state at its end
* `e`, `y`: the draw, an event type and a pre-event state
* `a`: the action

The result is a tree over `treeSig S occ` whose outcomes are histories. -/
def unfoldAfter (n : ℕ) (h : List (Move S X)) (x : X) (e : S.E) (y : X) (a : S.A) :
    Responsibility.GTree (treeSig S occ) (List (Move S X)) K :=
  mkChance (.outcome h) <| (G.land e y a).normal.entries.map fun xw =>
    (xw.2, unfold G opened π occ n (h ++ [⟨x, e, y, a, xw.1⟩]) xw.1)

/-- the part of the unfolding after the draw `(e, y)`: the node of the mover, by cases as in
`unfold`.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`: the fuel left after the move
* `h`, `x`: the history before the move and the state at its end
* `e`, `y`: the draw, an event type and a pre-event state

The result is a tree over `treeSig S occ` whose outcomes are histories. -/
def unfoldNode (n : ℕ) (h : List (Move S X)) (x : X) (e : S.E) (y : X) :
    Responsibility.GTree (treeSig S occ) (List (Move S X)) K :=
  match S.kind (S.owner e) with
  | .ambiguity =>
      mkAmbiguity (.outcome h) ((G.menuAt e y).map (unfoldAfter G opened π occ n h x e y))
  | .chance =>
      mkAmbiguity (.outcome h)
        (((G.menuAt e y).take 1).map (unfoldAfter G opened π occ n h x e y))
  | .player =>
      if G.isDecision opened e y then
        if hl : G.label e y ∈ occ then
          .decision ⟨G.label e y, hl⟩ fun i =>
            match (G.menuAt e y)[i.val]? with
            | some a => unfoldAfter G opened π occ n h x e y a
            | none => .outcome h
        else .outcome h
      else if opened (S.owner e) then
        mkAmbiguity (.outcome h)
          (((G.menuAt e y).take 1).map (unfoldAfter G opened π occ n h x e y))
      else
        mkChance (.outcome h) <| (π e (G.infoAt e y)).normal.entries.map fun aw =>
          (aw.2, unfoldAfter G opened π occ n h x e y aw.1)

/-- **one move of the unfolding**, with its parts named.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`: the fuel left after the move
* `h`, `x`: the history before the move and the state at its end

The result is that `unfold … (n + 1) h x` is the (contracted) chance node over the draws
`(e, y)` with the subtrees `unfoldNode … n h x e y`; it holds by definition. -/
theorem unfold_succ (n : ℕ) (h : List (Move S X)) (x : X) :
    unfold G opened π occ (n + 1) h x =
      mkChance (.outcome h) ((G.pre x).normal.entries.map fun pw =>
        (pw.2, unfoldNode G opened π occ n h x pw.1.1 pw.1.2)) :=
  rfl

variable {G opened π occ}

/-- the resolution of `unfoldAfter` from resolutions of the unfoldings after the move.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`, `h`, `x`, `e`, `y`: as in `unfoldAfter`
* `rr`: a resolution of the unfolding after every move `m`
* `a`: the action

The result is a resolution of `unfoldAfter … n h x e y a`, on the subtree of the landing state
`x'` equal to `rr ⟨x, e, y, a, x'⟩`. -/
def resAfter {n : ℕ} {h : List (Move S X)} (x : X) (e : S.E) (y : X)
    (rr : (m : Move S X) → Responsibility.Res (unfold G opened π occ n (h ++ [m]) m.dst))
    (a : S.A) : Responsibility.Res (unfoldAfter G opened π occ n h x e y a) :=
  resChance (d := .outcome h) ()
    (f := fun xw : X × K =>
      (xw.2, unfold G opened π occ n (h ++ [(⟨x, e, y, a, xw.1⟩ : Move S X)]) xw.1))
    (fun xw => rr ⟨x, e, y, a, xw.1⟩) (G.land e y a).normal.entries

/-- the resolution of `unfoldNode` from a position in the menu and resolutions of the parts
after the actions.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`, `h`, `x`, `e`, `y`: as in `unfoldNode`
* `k`: the position of the action that the ambiguity agent takes, if it is its move
* `ra`: a resolution of the part after every action

The result is a resolution of `unfoldNode … n h x e y`. -/
def resNode {n : ℕ} {h : List (Move S X)} {x : X} {e : S.E} {y : X} (k : ℕ)
    (ra : (a : S.A) → Responsibility.Res (unfoldAfter G opened π occ n h x e y a)) :
    Responsibility.Res (unfoldNode G opened π occ n h x e y) :=
  resKind
    (resAmb (d := .outcome h) () ra k (G.menuAt e y))
    (resAmb (d := .outcome h) () ra 0 ((G.menuAt e y).take 1))
    (resIte (c := G.isDecision opened e y = true)
      (resDite (c := G.label e y ∈ occ)
        (A := fun hl => .decision (S := treeSig S occ) ⟨G.label e y, hl⟩ fun i =>
          match (G.menuAt e y)[i.val]? with
          | some a => unfoldAfter G opened π occ n h x e y a
          | none => .outcome h)
        (fun hl => resDec (Sg := treeSig S occ) (d := .outcome h) () ra ⟨G.label e y, hl⟩
          fun i => (G.menuAt e y)[i.val]?)
        (B := .outcome h) ())
      (resIte (c := opened (S.owner e) = true)
        (resAmb (d := .outcome h) () ra 0 ((G.menuAt e y).take 1))
        (resChance (d := .outcome h) ()
          (f := fun aw : S.A × K => (aw.2, unfoldAfter G opened π occ n h x e y aw.1))
          (fun aw => ra aw.1) (π e (G.infoAt e y)).normal.entries)))
    (S.kind (S.owner e))

variable (G opened π occ)

/-- **The resolution of the unfolded tree that belongs to a resolution per history** (task 4.1,
question B6): at the ambiguity node of the draw `(e, y)` after the moves `h'` made since `h` it
chooses the successor at the position `ρ h' e y` of the menu (cut off at the last position, as
`pointAt` does).

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `unfold`
* `n`: the fuel

Its unnamed arguments are the fuel `n`, the resolution `ρ` per history, read at the moves made
since `h`, the history `h` and the state `x`; the result is a resolution of
`unfold G opened π occ n h x`. -/
def treeRes : (n : ℕ) → HistRes S X → (h : List (Move S X)) → (x : X) →
    Responsibility.Res (unfold G opened π occ n h x)
  | 0, _, _, _ => ()
  | n + 1, ρ, h, x =>
      resChance (d := .outcome h) ()
        (f := fun pw : (S.E × X) × K => (pw.2, unfoldNode G opened π occ n h x pw.1.1 pw.1.2))
        (fun pw => resNode (ρ [] pw.1.1 pw.1.2) fun a =>
          resAfter x pw.1.1 pw.1.2 (fun m => treeRes n (fun h' => ρ (m :: h')) (h ++ [m]) m.dst) a)
        (G.pre x).normal.entries

end TreeRes

end SafeAgents.Resp
