import Trial.Resp.Apply
import Responsibility.Results.ASM
import Responsibility.Results.Cumulation
import Responsibility.Results.IND
import Responsibility.Results.SweepHH
import Responsibility.Results.WeightedIND

/-!
# A player that acts for a group as one: degrees of responsibility (trial, for review)

Plan task 6.6. The finer model has the members, the coarser one has one player in their place. How
does the player's degree of responsibility relate to the group degree of its members? There are
three steps between the two models, and they are treated one by one.

1. **Who moves**: the tree stays, and the player makes the moves of its members.
   * `degree_asOne`: **equal** for every measure that looks only at which moves are the group's,
     among them the three of `Trial/Resp/ApplyGroups.lean` (`ownOnly_of_apply`, `view_asOne`).
   * `degree_asOne_le`: for the atom closures, among them the library's main measure `eodpsuw_t`,
     the degree of the player is **at most** that of the members; `degree_asOne_flat`: equal if no
     member moves after another one. `handOver_strict`: 0 against 1.
2. **How many moves**: the player makes one move in place of two consecutive ones, where whoever
   moves knows everything that has happened.
   * `degree_oneMove`: **equal** for the measures with the library's axiom (IND), among them the
     variants 0 and 1; `degree_oneMove_le`: at most, for the atom closures.
   * `oneMove_odquws`: not for variant 3: 1 for the player and 2 for the members.
3. **What is known**: the player knows at its move what the member who moves does not know.
   * `startCoin_clbodm`: in the example variant 0 gives the same degrees; `startCoin_lbods`,
     `startCoin_odquws`, `startCoin_eodpsuw_t`: the variants 1 and 3 and the main measure give the
     player **less** than the members in one place and **more** in another, so that no inequality
     holds in general.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `behindGroup`, and the trees of the example.
-/

namespace SafeAgents

open Resp

namespace Entity

section General

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {R : Responsibility.RF K}
  {M E O : Type} [Fintype M] [DecidableEq M] [DecidableEq E]

/-- **The players of the finer model behind a group of players of the coarser one.**

* `[Fintype M]`, `[DecidableEq E]`: `M` is finite; equality in `E` can be decided
* `M`, `E`: the players of the finer and of the coarser model
* `a`: the actor map: for which player of the coarser model a player of the finer one stands
* `C`: the group of players of the coarser model; for one player `e` it is `{e}`

The result is a group of players of the finer model. -/
def behindGroup (a : M → E) (C : Responsibility.Group E) : Responsibility.Group M :=
  Finset.univ.filter fun i => a i ∈ C

/-! ### Who moves -/

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The degree of a player that makes the moves of its members is the group degree of the
members**, on the same tree and for every measure that looks only at which moves are the group's.

* `[Fintype M]`, `[DecidableEq M]`, `[DecidableEq E]`, `[DecidablePred ε]`: `M` is finite; equality
  in `M` can be decided; equality in `E` can be decided; it can be decided whether `ε` holds
* `hO`: `R.OwnOnly`
* `K`, `M`, `E`, `O`: the scalars, the players of the two models and the outcomes (implicit)
* `R`: the measure (implicit), `hO`: it depends on the owners only through what the group owns
* `S`, `ag`, `T`: the signature, the owners in the finer model and the tree
* `a`: the actor map
* `ε`: the undesired outcomes, a decidable set
* `C`: the group of players of the coarser model
* `p`: the position

The result is the pair of equations, for the backward and the forward degree. -/
theorem degree_asOne (hO : R.OwnOnly) (S : Responsibility.Sig) (ag : Responsibility.OwnerMap S M)
    (T : Responsibility.GTree S O K) (a : M → E) (ε : Responsibility.Event O) [DecidablePred ε]
    (C : Responsibility.Group E) (p : Responsibility.Path T) :
    R.Rb S (a ∘ ag) T ε C p = R.Rb S ag T ε (behindGroup a C) p ∧
      R.Rf S (a ∘ ag) T ε C p = R.Rf S ag T ε (behindGroup a C) p :=
  hO S (a ∘ ag) ag T ε C (behindGroup a C) (fun y => by simp [behindGroup]) p

/-- the three measures of `Trial/Resp/ApplyGroups.lean` look only at which moves are the group's.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hR`: `R = Responsibility.clbodm K ∨ R = Responsibility.lbods K ∨ R = Responsibility.odquws fun
  {I} [DecidableEq I] ↦ Responsibility.ownerInfos K`
* `K`: the scalars (implicit)
* `R`: the measure (implicit), `hR`: it is variant 0, 1 or 3

The result is the property that `degree_asOne` asks for. -/
theorem ownOnly_of_apply (hR : R = Responsibility.clbodm K ∨ R = Responsibility.lbods K ∨
    R = Responsibility.odquws (Responsibility.ownerInfos K)) : R.OwnOnly := by
  rcases hR with rfl | rfl | rfl
  · exact Responsibility.clbodm_OwnOnly
  · exact Responsibility.Cumulation.lbods_OwnOnly
  · exact Responsibility.odquws_OwnOnly

/-- **On an unfolded model**: for the variants 0, 1 and 3 the degree of a player that makes the
moves of its members is their group degree.

* `K`, `E`: the scalars, the players of the coarser model (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq E]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `[Fintype S.M]`, `[DecidablePred ε]`: `K` is a field; `K` is linearly ordered;
  sums and products in `K` respect the order strictly; equality in `E` can be decided; equality in
  `K` can be decided; equality in `X` can be decided; `S.M` is finite; it can be decided whether `ε`
  holds
* `R`, `hR`: as in `ownOnly_of_apply`
* `S`, `X`: the signature and the states (implicit)
* `G`, `opened`, `π`, `x₀`: the model, the movers whose choices are kept open, the behaviour of the
  others and the start
* `ε`: the undesired histories, a decidable set
* `a`, `C`: the actor map and the group of players of the coarser model
* `q`: a position of the tree view

The result is the pair of equations, for the backward and the forward degree. -/
theorem view_asOne (hR : R = Responsibility.clbodm K ∨ R = Responsibility.lbods K ∨
      R = Responsibility.odquws (Responsibility.ownerInfos K)) {S : GameSig} {X : Type}
    [DecidableEq K] [DecidableEq X] [Fintype S.M] (G : EventGameForm S X K) (opened : S.M → Bool)
    (π : Profile S K) (x₀ : X) (ε : List (Move S X) → Prop) [DecidablePred ε] (a : S.M → E)
    (C : Responsibility.Group E) (q : Responsibility.Path (treeView G opened π x₀)) :
    R.Rb _ (a ∘ treeOwner S (occLabels G opened x₀)) (treeView G opened π x₀) ε C q =
        viewRb R G opened π x₀ ε (behindGroup a C) q ∧
      R.Rf _ (a ∘ treeOwner S (occLabels G opened x₀)) (treeView G opened π x₀) ε C q =
        viewRf R G opened π x₀ ε (behindGroup a C) q :=
  degree_asOne (ownOnly_of_apply hR) _ _ _ a ε C q

/-- **For an atom closure the degree of the player is at most the group degree of its members.** An
atom closure is the greatest degree of a part of the group that does not separate moves of one
player that follow each other; a player has fewer such parts than its members.

* `K`, `M`, `E`, `O`: the scalars, the players of the finer model, the players of the coarser model,
  the outcomes (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype M]`, `[DecidableEq M]`,
  `[DecidableEq E]`, `[DecidablePred ε]`: `K` is a field; `K` is linearly ordered; sums and products
  in `K` respect the order strictly; `M` is finite; equality in `M` can be decided; equality in `E`
  can be decided; it can be decided whether `ε` holds
* `R`, `hO`, `S`, `ag`, `T`, `a`, `ε`, `C`, `p`: as in `degree_asOne`; the measure is the closure
  of `R`

The result is the pair of inequalities, for the backward and the forward degree. -/
theorem degree_asOne_le (hO : R.OwnOnly) (S : Responsibility.Sig)
    (ag : Responsibility.OwnerMap S M) (T : Responsibility.GTree S O K) (a : M → E)
    (ε : Responsibility.Event O) [DecidablePred ε] (C : Responsibility.Group E)
    (p : Responsibility.Path T) :
    R.atomClosure.Rb S (a ∘ ag) T ε C p ≤ R.atomClosure.Rb S ag T ε (behindGroup a C) p ∧
      R.atomClosure.Rf S (a ∘ ag) T ε C p ≤ R.atomClosure.Rf S ag T ε (behindGroup a C) p := by
  have e : ∀ L, _ := fun L => hO S (Responsibility.agFict (a ∘ ag) L)
    (Responsibility.agFict ag L) T ε {none} {none}
    (fun y => by rw [Responsibility.agFict_mem_iff, Responsibility.agFict_mem_iff]) p
  have hs : ∀ L ∈ Responsibility.atomSets (a ∘ ag) T C,
      L ∈ Responsibility.atomSets ag T (behindGroup a C) := fun L hL => by
    rw [Responsibility.mem_atomSets] at hL ⊢
    refine ⟨?_, fun pr hpr h => hL.2 pr hpr (congrArg a h)⟩
    rw [← Responsibility.labelsOf_congr (ag := a ∘ ag) (G := C) fun y => by simp [behindGroup]]
    exact hL.1
  exact ⟨R.atomClosure_Rb_le _ T ε fun L hL =>
      (e L).1.le.trans (R.le_atomClosure_Rb ag T ε (hs L hL) p),
    R.atomClosure_Rf_le _ T ε fun L hL =>
      (e L).2.le.trans (R.le_atomClosure_Rf ag T ε (hs L hL) p)⟩

/-- **For an atom closure the two degrees are the same if no member moves after another member of
the same player.**

* `K`, `M`, `E`, `O`: the scalars, the players of the finer model, the players of the coarser model,
  the outcomes (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype M]`, `[DecidableEq M]`,
  `[DecidableEq E]`, `[DecidablePred ε]`: `K` is a field; `K` is linearly ordered; sums and products
  in `K` respect the order strictly; `M` is finite; equality in `M` can be decided; equality in `E`
  can be decided; it can be decided whether `ε` holds
* `R`, `hO`, `S`, `ag`, `T`, `a`, `ε`, `C`, `p`: as in `degree_asOne_le`
* `hn`: of two moves of one player of the coarser model that follow each other in the tree, both
  are made by the same member

The result is the pair of equations, for the backward and the forward degree. -/
theorem degree_asOne_flat (hO : R.OwnOnly) (S : Responsibility.Sig)
    (ag : Responsibility.OwnerMap S M) (T : Responsibility.GTree S O K) (a : M → E)
    (hn : ∀ pr ∈ T.nestPairs, a (ag pr.1) = a (ag pr.2) → ag pr.1 = ag pr.2)
    (ε : Responsibility.Event O) [DecidablePred ε] (C : Responsibility.Group E)
    (p : Responsibility.Path T) :
    R.atomClosure.Rb S (a ∘ ag) T ε C p = R.atomClosure.Rb S ag T ε (behindGroup a C) p ∧
      R.atomClosure.Rf S (a ∘ ag) T ε C p = R.atomClosure.Rf S ag T ε (behindGroup a C) p :=
  R.atomClosure_eq_of hO (a ∘ ag) ag T ε (Responsibility.RF.atomSets_congr
    (fun y => by simp [behindGroup]) fun pr hpr => ⟨hn pr hpr, congrArg a⟩) p

/-! ### How many moves -/

section OneMove

variable {S : Responsibility.Sig} (y' : S.Y) (ι : Responsibility.Ix) (ag : Option S.Y → M)
  (a : M → E) (e : E) (h1 : a (ag none) = e) (h2 : a (ag (some y')) = e)
  {T : Responsibility.GTree (S.addLabel (.opt ι)) O K}
  {T' : Responsibility.GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
  (hT : T.WF) (hT' : T'.WF)
  (h : Responsibility.Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
  (ε : Responsibility.Event O) [DecidablePred ε] (C : Responsibility.Group E)
  (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1) (c3 : T'.countLabel none = 1)
  (c4 : T'.countLabel (some none) = 0) (c5 : T'.countLabel (some (some y')) = 0)
  (q : Responsibility.Path T') (hq : q.subtree.isOutcome = true)

include h1 h2 hT hT' c1 c2 c3 c4 c5 hq

omit [IsStrictOrderedRing K] in
/-- **One move in place of two**: two consecutive moves of members, made by whoever moves in full
knowledge of what has happened, are replaced by one move of the player that acts for them. For a
measure with (IND) the degree of the player at an outcome is the group degree of the members.

* `[Field K]`, `[LinearOrder K]`, `[Fintype M]`, `[DecidableEq M]`, `[DecidableEq E]`,
  `[DecidablePred ε]`: `K` is a field; `K` is linearly ordered; `M` is finite; equality in `M` can
  be decided; equality in `E` can be decided; it can be decided whether `ε` holds
* `y'`: a decision node
* `ι`: the index of the variant
* `h1`, `h2`, `hT`, `hT'`: `a (ag none) = e`; `a (ag (some y')) = e`; `T.WF`; `T'.WF`
* `hO`, `hI`: `R.OwnOnly`; `R.IND`
* `K`, `M`, `E`, `O`: the scalars, the players of the two models and the outcomes (implicit)
* `R`: the measure (implicit), `hO`: it looks only at which moves are the group's, `hI`: it has the
  library's axiom (IND)
* `S`: the labels of the other moves (implicit), with `y'`: that of the second of the two moves, and
  `ι`: the actions of the first move besides the one that leads to the second
* `ag`: the owners in the finer model; `none` is the first of the two moves
* `a`, `e`: the actor map and the player, `h1`, `h2`: it acts for the owners of both moves
* `T`, `T'`: the finer and the coarser tree (implicit), `hT`, `hT'`: well formed, `h`: the second
  comes from the first by merging two consecutive moves
* `ε`, `C`: the undesired outcomes and the group of players of the coarser model
* `c1`, `c2`, `c3`, `c4`, `c5`: the two moves and the merged one occur once, and the two do not
  occur in the coarser tree: this is what full knowledge means
* `q`, `hq`: the position, an outcome of the coarser tree

The result is the equation of the backward degrees. -/
theorem degree_oneMove (hO : R.OwnOnly) (hI : R.IND) :
    R.Rb _ (fun z : Option (Option S.Y) => z.elim e (a ∘ ag)) T' ε C q =
      R.Rb _ ag T ε (behindGroup a C) (h.back Responsibility.IND.bk q) := by
  subst h1
  have k := (hI S y' ι (a ∘ ag) hT hT' h ε C h2.symm c1 c2 c3 c4 c5 q).1 hq
  have k' := (degree_asOne hO _ ag T a ε C (h.back Responsibility.IND.bk q)).1
  exact k.trans k'

/-- **One move in place of two, for an atom closure**: the degree of the player at an outcome is at
most the group degree of the members.

* `K`, `M`, `E`, `O`: the scalars, the players of the finer model, the players of the coarser model,
  the outcomes (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype M]`, `[DecidableEq M]`,
  `[DecidableEq E]`, `[DecidablePred ε]`: `K` is a field; `K` is linearly ordered; sums and products
  in `K` respect the order strictly; `M` is finite; equality in `M` can be decided; equality in `E`
  can be decided; it can be decided whether `ε` holds
* `R`: an element of `Responsibility.RF K`
* `S`: an element of `Responsibility.Sig`
* `y'`: a decision node
* `ι`: the index of the variant
* `ag`: an element of `Option S.Y → M`
* `a`: what each member decides at
* `e`: an event
* `T`: the tree with the labels (implicit)
* `T'`: an element of `Responsibility.GTree ((S.addLabel ι.opt).addLabel ((S.act y').sum ι)) O K`
* `ε`: the undesired outcomes, a decidable set
* `C`: an element of `Responsibility.Group E`
* `q`: a path in the second tree
* `h1`, `h2`, `hT`, `hT'`: `a (ag none) = e`; `a (ag (some y')) = e`; `T.WF`; `T'.WF`
* `c1`, `c2`, `c3`, `c4`: `Responsibility.GTree.countLabel none T = 1`;
  `Responsibility.GTree.countLabel (some y') T = 1`; `Responsibility.GTree.countLabel none T' = 1`;
  `Responsibility.GTree.countLabel (some none) T' = 0`
* `c5`, `hq`, `hI`: `Responsibility.GTree.countLabel (some (some y')) T' = 0`; `q.subtree.isOutcome
  = true`; `R.atomClosure.IND`
* `hO`: the measure `R` looks only at which moves are the group's, `hI`: its closure has (IND)
* all other arguments: as in `degree_oneMove`

The result is the inequality of the backward degrees. -/
theorem degree_oneMove_le (hO : R.OwnOnly) (hI : R.atomClosure.IND) :
    R.atomClosure.Rb _ (fun z : Option (Option S.Y) => z.elim e (a ∘ ag)) T' ε C q ≤
      R.atomClosure.Rb _ ag T ε (behindGroup a C) (h.back Responsibility.IND.bk q) := by
  subst h1
  have k := (hI S y' ι (a ∘ ag) hT hT' h ε C h2.symm c1 c2 c3 c4 c5 q).1 hq
  have k' := (degree_asOne_le hO _ ag T a ε C (h.back Responsibility.IND.bk q)).1
  exact le_of_eq_of_le k k'

end OneMove

/-- the measures to which the two theorems on one move apply.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `K`: the scalars

The result: the variants 0 and 1 have both properties of `degree_oneMove`, and the main measure is
the closure of a measure with the first property and has (IND) itself. -/
theorem oneMove_measures (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ((Responsibility.clbodm K).OwnOnly ∧ (Responsibility.clbodm K).IND) ∧
      ((Responsibility.lbods K).OwnOnly ∧ (Responsibility.lbods K).IND) ∧
      (Responsibility.eodpsuw (Responsibility.ownerInfos K)).OwnOnly ∧
      (Responsibility.eodpsuw (Responsibility.ownerInfos K)).atomClosure.IND :=
  ⟨⟨Responsibility.clbodm_OwnOnly, Responsibility.clbodm_IND⟩,
    ⟨Responsibility.Cumulation.lbods_OwnOnly, Responsibility.lbods_IND⟩,
    Responsibility.eodpsuw_ownOnly, Responsibility.eodpsuw_t_IND⟩

end General

/-! ### The hand-over: an atom closure can give the player less -/

/-- **Strictly less for an atom closure.** One member can hand the decision over to the other one,
who can act safely or not; the first hands over and the second acts safely. It has no parameters.

The result, for the closure of variant 6 (`odrsuw_t`): the group of the two members has the degree
1, and one player that makes both moves has the degree 0. -/
theorem handOver_strict :
    (Responsibility.odrsuw_t ℚ).Rb _ ((fun _ : Bool => ()) ∘ Responsibility.GSMlimit.ag'')
        Responsibility.GSMlimit.V Responsibility.RF.ShootIAT.ε' {()} Responsibility.GSMlimit.o1
          = 0 ∧
      (Responsibility.odrsuw_t ℚ).Rb _ Responsibility.GSMlimit.ag'' Responsibility.GSMlimit.V
        Responsibility.RF.ShootIAT.ε' (behindGroup (fun _ => ()) {()}) Responsibility.GSMlimit.o1
          = 1 := by
  constructor <;> decide +kernel

/-! ### Two moves of the example of hesitation: variant 3 adds up -/

open Responsibility.Examples.INDfail in
/-- **Variant 3 counts every move.** The first member can pass the matter on to the second one, who
can pass as well; both do. It has no parameters.

The result: the group of the two members has the degree 2, and one player that decides in one move
has the degree 1. -/
theorem oneMove_odquws :
    (Responsibility.odquws (Responsibility.ownerInfos ℚ)).Rb Sg₂ (fun _ => ()) T' ε {()} v5 = 1 ∧
      (Responsibility.odquws (Responsibility.ownerInfos ℚ)).Rb Sg₁ (fun z => z.isNone) T ε
        (behindGroup (fun _ : Bool => ()) {()}) (h.back Responsibility.IND.bk v5) = 2 := by
  constructor <;> decide +kernel

/-! ### What is known: the example of the coin -/

namespace StartCoin

/-- the labels: 0 for the decision whether to start, 1 and 2 for naming a side of the coin; each
has two actions. It has no parameters. The result is a signature of the library. -/
abbrev Sg : Responsibility.Sig :=
  { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

/-- the tree: first one decides whether to leave the matter (outcome 0) or to start it. If it is
started, a fair coin falls and one side is named: the right one (outcome 1) or the wrong one
(outcome 2).

* `l`: the label at which a side is named, for each side of the coin: the same label twice if the
  one who names the side does not see the coin

The result is a tree of the library. -/
def tree (l : Fin 2 → Fin 3) : Responsibility.GTree Sg (Fin 3) ℚ :=
  .decision (0 : Fin 3) ![.outcome 0, .chance (.fin 1) ![1 / 2, 1 / 2] fun s =>
    .decision (l s) fun a : Fin 2 => .outcome (if a = s then 1 else 2)]

/-- the finer model: the one who names the side does not see the coin. Its argument is the side.
The result is the label at which a side is named: always 1. -/
abbrev unseen : Fin 2 → Fin 3 := fun _ => 1

/-- the coarser model: the player sees the coin. Its argument is the side. The result is the label
at which a side is named: 1 or 2. -/
abbrev seen : Fin 2 → Fin 3 := ![1, 2]

/-- the owners in the finer model: member 0 decides whether to start, member 1 names the side. Its
argument is the label. The result is the member. -/
def own : Sg.Y → Fin 2 := ![0, 1, 1]

/-- the play in which the matter is left.

* `l`: the labels at which a side is named

The result is a position of the tree, an outcome. -/
def left (l : Fin 2 → Fin 3) : Responsibility.Path (tree l) := .cons (.dec (0 : Fin 2)) .here

/-- the play in which the matter is started, the coin shows side 0 and a side is named.

* `l`: the labels at which a side is named
* `a`: the side that is named: 0 is the right one

The result is a position of the tree, an outcome. -/
def said (l : Fin 2 → Fin 3) (a : Fin 2) : Responsibility.Path (tree l) :=
  .cons (.dec (1 : Fin 2)) (.cons (.chn (0 : Fin 2)) (.cons (.dec a) .here))

/-- the first set of undesired outcomes: the wrong side is named. Its argument is the outcome. The
result is a proposition. -/
def Wrong : Responsibility.Event (Fin 3) := fun o => o = 2

instance : DecidablePred Wrong := fun o => inferInstanceAs (Decidable (o = 2))

/-- the second set of undesired outcomes: the matter is left or the wrong side is named. Its
argument is the outcome. The result is a proposition. -/
def LeftOrWrong : Responsibility.Event (Fin 3) := fun o => o = 0 ∨ o = 2

instance : DecidablePred LeftOrWrong := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 2))

/-- the degrees that are compared, each as a pair: the player that sees the coin and makes both
moves, and the group of the two members, of whom the second does not see it.

* `R`: the measure

The result is the list of three pairs: undesired is the wrong side, and the right side was named;
undesired is the wrong side, and the wrong side was named; undesired is also to leave the matter,
and it was left. -/
def pairs (R : Responsibility.RF ℚ) : List (ℚ × ℚ) :=
  [(R.Rb Sg (fun _ => ()) (tree seen) Wrong {()} (said seen 0),
      R.Rb Sg own (tree unseen) Wrong (behindGroup (fun _ => ()) {()}) (said unseen 0)),
    (R.Rb Sg (fun _ => ()) (tree seen) Wrong {()} (said seen 1),
      R.Rb Sg own (tree unseen) Wrong (behindGroup (fun _ => ()) {()}) (said unseen 1)),
    (R.Rb Sg (fun _ => ()) (tree seen) LeftOrWrong {()} (left seen),
      R.Rb Sg own (tree unseen) LeftOrWrong (behindGroup (fun _ => ()) {()}) (left unseen))]

end StartCoin

open StartCoin

/-- **Variant 0** gives the player and the group the same degrees. It has no parameters.

The result is the list of the three pairs of `StartCoin.pairs`. -/
theorem startCoin_clbodm : pairs (Responsibility.clbodm ℚ) = [(0, 0), (1, 1), (1, 1)] := by
  decide +kernel

/-- **Variant 1** gives the player less in the first two cases and more in the third. It has no
parameters.

The result is the list of the three pairs of `StartCoin.pairs`. -/
theorem startCoin_lbods :
    pairs (Responsibility.lbods ℚ) = [(0, 1 / 2), (1, 3 / 2), (1, 1 / 2)] := by
  decide +kernel

/-- **Variant 3** gives the player less in the first two cases and more in the third. It has no
parameters.

The result is the list of the three pairs of `StartCoin.pairs`. -/
theorem startCoin_odquws : pairs (Responsibility.odquws (Responsibility.ownerInfos ℚ)) =
    [(0, 3 / 2), (1, 3 / 2), (1, 1 / 2)] := by
  decide +kernel

/-- **The main measure** of the library gives the player less in the first case and more in the
other two. It has no parameters.

The result is the list of the three pairs of `StartCoin.pairs`. -/
theorem startCoin_eodpsuw_t :
    pairs (Responsibility.eodpsuw_t ℚ) = [(0, 1 / 2), (1, 1 / 2), (1, 1 / 2)] := by
  decide +kernel

end Entity

end SafeAgents
