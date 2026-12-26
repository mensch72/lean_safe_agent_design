import Trial.Levels.EntityRelay
import Trial.Resp.EmbedRenaming

/-!
# From two-level models to the library's trees: rounds with finitely many options (trial)

Plan task 6.6, second round. A two-level model consists of two event game forms (the finite models
of the project): a coarse one with an entity as one player and a fine one with its members
(`notes/two-level-models.md`, Section 3). The measures of responsibility are defined on the trees
into which such forms unfold (`treeView`, `Trial/Resp/Unfold.lean`). This file shows for one class
of pairs that the two trees stand in the relation `carried` of `EntityRelay.lean`, so that the
theorems on a player and its members apply to them.

**The class** (`Rounds`): any number of rounds, with finitely many options and landings. In each
round the entity sees something of the state and chooses a pair of options in one move; or its two
members choose one option each, one after the other, the second without being told what the first
has done; each member knows some function of what the entity sees. Then the next state is drawn.
What others do is part of this draw.

* `Rounds.coarse`, `Rounds.fine`: the two forms.
* `Rounds.relay`: how a move of the entity is carried out by the two moves of its members.
* The theorem on the two trees is in `EntityRoundsTree.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Rounds`, `Rounds.Proper`, `Rounds.coarse`, `Rounds.fine`; technical: `Rounds.joint`,
`Rounds.coarseSig`, `Rounds.fineSig`, `Rounds.index`, `Rounds.relay`, `Rounds.back`.
-/

namespace SafeAgents

open Responsibility (GTree)
open Resp

namespace Entity

/-- **Rounds in which two members move for one entity.**

* `X`: the states at which a round starts
* `B`: what the entity can see
* `B'`: what a member can know
* `A`: the options of the members
* `K`: the scalars of the probabilities

The result is the type of such data. -/
structure Rounds (X B B' A K : Type) where
  /-- what the entity sees at the start of a round -/
  sees : X → B
  /-- what a member knows when it moves, by what the entity sees; `false` is the first member and
  `true` the second -/
  knows : Bool → B → B'
  /-- the options of a member, by what it knows -/
  menu : Bool → B' → List A
  /-- whether no round follows -/
  ended : X → Bool
  /-- the law of the next state, by the options of the first and of the second member -/
  land : X → A → A → FinDist K X
  /-- a bound on the number of rounds that are left -/
  rank : X → ℕ

namespace Rounds

variable {X B B' A K : Type}

/-- **The conditions on the data**: real choices, and a next state after each.

* `[Zero K]`: the 0 of `K`
* `X`, `B`, `B'`, `A`, `K`: as in `Rounds` (implicit)
* `R`: the rounds

The result is a proposition. -/
structure Proper [Zero K] (R : Rounds X B B' A K) : Prop where
  /-- every member has at least two options at every move -/
  two : ∀ i b, 2 ≤ (R.menu i b).length
  /-- no option is listed twice -/
  nodup : ∀ i b, (R.menu i b).Nodup
  /-- some state is drawn after every pair of options -/
  lands : ∀ x a a', ∃ y, (R.land x a a').Charges y

/-- the options of the entity: the pairs of options of its members.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `b`: an element of `B`
* `R`: the rounds, `b`: what the entity sees

The result is a list of pairs. -/
def joint (R : Rounds X B B' A K) (b : B) : List (A × A) :=
  R.menu false (R.knows false b) ×ˢ R.menu true (R.knows true b)

variable [DecidableEq B] [DecidableEq B'] [DecidableEq A]

/-- the signature of the coarse form: one player with one type of event, who chooses a pair.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `[DecidableEq B]`, `[DecidableEq A]`: equality in `B` can be decided; equality in `A` can be
  decided
* `R`: the rounds

The result is a signature of the project. -/
abbrev coarseSig (R : Rounds X B B' A K) : GameSig where
  M := Unit
  E := Unit
  B := B
  A := A × A
  kind _ := .player
  owner _ := ()
  menu _ b := R.joint b

/-- the signature of the fine form: two players with one type of event each.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `[DecidableEq B']`, `[DecidableEq A]`: equality in `B'` can be decided; equality in `A` can be
  decided
* `R`: the rounds

The result is a signature of the project. -/
abbrev fineSig (R : Rounds X B B' A K) : GameSig where
  M := Bool
  E := Bool
  B := B'
  A := A
  kind _ := .player
  owner e := e
  menu := R.menu

/-- **The coarse form**: the entity chooses a pair of options in one move, which takes the time 1.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `[DecidableEq B]`, `[DecidableEq A]`, `[One K]`: equality in `B` can be decided; equality in `A`
  can be decided; the 1 of `K`
* `R`: the rounds

The result is an event game form on the states at which a round starts. -/
def coarse [One K] (R : Rounds X B B' A K) : EventGameForm R.coarseSig X K where
  info _ x := R.sees x
  pre x := if R.ended x then ⟨[]⟩ else FinDist.pure ((), x)
  land _ x a := R.land x a.1 a.2
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank := R.rank

/-- **The fine form**: the first member chooses, then the second one, who is not told what the first
has done; the first of the two moves takes no time and the second takes the time 1.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `[DecidableEq B']`, `[DecidableEq A]`, `[Zero K]`, `[One K]`: equality in `B'` can be decided;
  equality in `A` can be decided; the 0 of `K`; the 1 of `K`
* `R`: the rounds

The result is an event game form. Its states are those of the coarse form with what the first
member has done in this round, if it has moved. -/
def fine [Zero K] [One K] (R : Rounds X B B' A K) :
    EventGameForm R.fineSig (X × Option A) K where
  info i y := R.knows i (R.sees y.1)
  pre y := if y.2.isSome then FinDist.pure (true, y) else
    if R.ended y.1 then ⟨[]⟩ else FinDist.pure (false, y)
  land _ y a := y.2.elim (FinDist.pure (y.1, some a)) fun a₁ =>
    (R.land y.1 a₁ a).map fun x => (x, none)
  hold m := WaitLaw.fixed (if m.e then 1 else 0)
  wp e _ := e
  rank y := y.2.elim (2 * R.rank y.1) fun _ => 2 * R.rank y.1 - 1

/-! ### How the pairs are carried out -/

/-- the place of a pair of options in the list of the entity.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `[DecidableEq A]`: equality in `A` can be decided
* `b`: an element of `B`
* `R`: the rounds, `b`: what the entity sees
* `i`, `j`: the places of the two options in the lists of the members

The result is the place. -/
def index (R : Rounds X B B' A K) (b : B)
    (i : Fin ((R.menu false (R.knows false b)).length - 1 + 1))
    (j : Fin ((R.menu true (R.knows true b)).length - 1 + 1)) :
    Fin ((R.joint b).length - 1 + 1) :=
  match (R.menu false (R.knows false b))[i.val]?, (R.menu true (R.knows true b))[j.val]? with
  | some a, some a' => Fin.ofNat _ ((R.joint b).idxOf (a, a'))
  | _, _ => 0

omit [DecidableEq B] [DecidableEq B'] in
/-- at this place there is the pair.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `[DecidableEq A]`: equality in `A` can be decided
* `b`: an element of `B`
* `hi`, `hj`: `(R.menu false (R.knows false b))[↑i]? = some a`; `(R.menu true (R.knows true b))[↑j]?
  = some a'`
* `R`: the rounds, `b`: what the entity sees
* `i`, `j`, `a`, `a'`: the places and the two options (implicit), `hi`, `hj`: they belong together

The result is the equation. -/
theorem index_spec (R : Rounds X B B' A K) (b : B)
    {i : Fin ((R.menu false (R.knows false b)).length - 1 + 1)}
    {j : Fin ((R.menu true (R.knows true b)).length - 1 + 1)} {a a' : A}
    (hi : (R.menu false (R.knows false b))[i.val]? = some a)
    (hj : (R.menu true (R.knows true b))[j.val]? = some a') :
    (R.joint b)[(R.index b i j).val]? = some (a, a') := by
  have hm : (a, a') ∈ R.joint b :=
    List.mem_product.2 ⟨List.mem_of_getElem? hi, List.mem_of_getElem? hj⟩
  have hlt := List.idxOf_lt_length_iff.2 hm
  have he : (R.index b i j).val = (R.joint b).idxOf (a, a') := by
    simp only [index, hi, hj, Fin.ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [he, List.getElem?_eq_getElem hlt, List.getElem_idxOf]

/-- **How the moves of the entity are carried out**: the first member moves, then the second.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`: equality in `B` can be decided; equality
  in `B'` can be decided; equality in `A` can be decided
* `R`: the rounds
* `occ`, `occ'`: the labels of the tree of the coarse form and of that of the fine one
* `hl`: for each label of the entity those of its members are there
* `y`: the label of the move of the entity

The result is the relay. The second member's label does not say what the first has done. -/
def relay (R : Rounds X B B' A K) (occ : List R.coarseSig.Label) (occ' : List R.fineSig.Label)
    (hl : ∀ b, ((), b) ∈ occ → ∀ i, (i, R.knows i b) ∈ occ')
    (y : (treeSig R.coarseSig occ).Y) :
    Relay (treeSig R.fineSig occ') ((treeSig R.coarseSig occ).Act y) :=
  .move (S := treeSig R.fineSig occ') ⟨(false, R.knows false y.1.2), hl _ y.2 false⟩ fun i =>
    .move (S := treeSig R.fineSig occ') ⟨(true, R.knows true y.1.2), hl _ y.2 true⟩ fun j =>
      .done (R.index y.1.2 i j)

/-- the two moves of the members in place of one move of the entity.

* `X`, `B`, `B'`, `A`, `K`: the states at which a round starts, what the entity can see, what a
  member can know, the options of the members, the scalars of the probabilities (implicit)
* `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`: equality in `B` can be decided; equality
  in `B'` can be decided; equality in `A` can be decided
* `m`: an element of `Move R.coarseSig X`
* `R`: the rounds, `m`: the move of the entity

The result is a history of the fine form. -/
def back (R : Rounds X B B' A K) (m : Move R.coarseSig X) :
    List (Move R.fineSig (X × Option A)) :=
  [⟨(m.y, none), false, (m.y, none), m.a.1, (m.y, some m.a.1)⟩,
    ⟨(m.y, some m.a.1), true, (m.y, some m.a.1), m.a.2, (m.dst, none)⟩]

/-! ### Tools on chance nodes -/

section Chance

variable {Sg Sg' : Responsibility.Sig} {O O' : Type}

omit [DecidableEq B] [DecidableEq B'] [DecidableEq A] in
/-- the members' tree of a chance node that may be left out.

* `[Zero K]`: the 0 of `K`
* `l`: an element of `List (K × Responsibility.GTree Sg' O' K)`
* `Sg`, `Sg'`, `O`, `O'`, `K`: the labels, the outcomes and the scalars (implicit)
* `c`, `g`: as in `carried`
* `d`: the tree for the empty list, `l`: the weights and the trees

The result is the equation. -/
theorem carried_mkChance [Zero K] (c : ∀ y, Relay Sg (Sg'.Act y)) (g : O' → O)
    (d : GTree Sg' O' K) (l : List (K × GTree Sg' O' K)) :
    carried c g (mkChance d l) =
      mkChance (carried c g d) (l.map fun p => (p.1, carried c g p.2)) := by
  match l with
  | [] => rfl
  | [p] => rfl
  | p :: q :: l =>
    have e : ∀ i : ℕ, ((p :: q :: l).map fun p => (p.1, carried c g p.2)).getD i
        (0, carried c g d) = (((p :: q :: l).getD i (0, d)).1,
          carried c g ((p :: q :: l).getD i (0, d)).2) := fun i =>
      List.getD_map (p :: q :: l) (0, d) fun p : K × GTree Sg' O' K => (p.1, carried c g p.2)
    have hl : (l.map fun p => (p.1, carried c g p.2)).length = l.length := List.length_map _
    show GTree.chance (.fin (l.length + 1)) (fun i => ((p :: q :: l).getD i.val (0, d)).1)
        (fun i => carried c g ((p :: q :: l).getD i.val (0, d)).2) =
      GTree.chance (.fin ((l.map fun p => (p.1, carried c g p.2)).length + 1))
        (fun i => (((p :: q :: l).map fun p => (p.1, carried c g p.2)).getD i.val
          (0, carried c g d)).1)
        fun i => (((p :: q :: l).map fun p => (p.1, carried c g p.2)).getD i.val
          (0, carried c g d)).2
    simp only [e]
    rw [hl]

omit [DecidableEq B] [DecidableEq B'] [DecidableEq A] in
/-- the tree for the empty list does not matter for others.

* `[Zero K]`: the 0 of `K`
* `h`: `l ≠ []`
* `Sg`, `O`, `K`: the labels, the outcomes and the scalars (implicit)
* `d`, `d'`: two trees for the empty list
* `l`: the weights and the trees (implicit), `h`: there are some

The result is the equation. -/
theorem mkChance_default [Zero K] (d d' : GTree Sg O K) {l : List (K × GTree Sg O K)}
    (h : l ≠ []) : mkChance d l = mkChance d' l := by
  match l with
  | [] => exact absurd rfl h
  | [p] => rfl
  | p :: q :: l =>
    have e : ∀ i : Fin (l.length + 1 + 1), (p :: q :: l).getD i.val (0, d) =
        (p :: q :: l).getD i.val (0, d') := fun i => by
      rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ i.isLt]
    exact congrArg₂ (GTree.chance (.fin (l.length + 1)))
      (funext fun i => congrArg Prod.fst (e i)) (funext fun i => congrArg Prod.snd (e i))

omit [DecidableEq B] [DecidableEq B'] [DecidableEq A] in
/-- the canonical form of a law whose points are renamed one to one.

* `α`, `β`: the points, the points of the lists (implicit)
* `[DecidableEq α]`, `[DecidableEq β]`, `[AddMonoid K]`, `[DecidableEq K]`: equality in `α` can be
  decided; equality in `β` can be decided; the elements of `K` can be added; equality in `K` can be
  decided
* `hf`: `Function.Injective f`
* `K`: the scalars (implicit), `α`, `β`: the points (implicit)
* `f`: the new names, `hf`: one to one
* `d`: the law

The result is the equation of the entries. -/
theorem normal_map_entries {α β : Type} [DecidableEq α] [DecidableEq β] [AddMonoid K]
    [DecidableEq K] {f : α → β} (hf : Function.Injective f) (d : FinDist K α) :
    (d.map f).normal.entries = d.normal.entries.map fun p => (f p.1, p.2) := by
  have hs : (d.map f).support = d.support.map f := by
    simp [FinDist.support, FinDist.map, List.filter_map, Function.comp_def]
  have hw : ∀ a, (d.map f).weight (f a) = d.weight a := fun a => by
    simp [FinDist.weight, FinDist.map, List.filter_map, Function.comp_def, hf.eq_iff]
  simp only [FinDist.normal, hs, List.dedup_map_of_injective hf, List.map_map]
  exact List.map_congr_left fun a _ => Prod.ext rfl (hw a)

end Chance

end Rounds

end Entity

end SafeAgents
