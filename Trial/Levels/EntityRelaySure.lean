import Trial.Levels.EntityRelayRisk

/-!
# A player that acts for a group as one: strict causation, variant 0 (trial, for review)

Plan task 6.6, second round. `carried c g T` is the tree of the members if `T` is that of the
player (`EntityRelay.lean`): one move of the player stands for any number of moves of members, and
the members know at most what the player knows and what was done since.

* **`degree_carried_clbodm`**: for **variant 0**, strict causation, the degree of the player is the
  group degree of its members, **whatever the members know**: no condition on their information is
  needed. The measure reads only whose move it is and which outcomes can still come.
* `degree_relabel_clbodm`: the same if only the information differs: every information set of the
  player lies in one of the members', in any way (`SigHom` of the library, whose map of labels need
  not be one to one).

For the other variants the information matters (`startCoin_lbods`, `startCoin_odquws`,
`startCoin_eodpsuw_t`): variant 1 is in `EntityRelayRaise.lean`, variant 3 in
`EntityRelayRisk.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Technical
definition: `settles`.
-/

namespace SafeAgents

open Responsibility (GTree Path Res Step)

namespace Entity

/-! ### What is certain -/

section Sure

variable {S : Responsibility.Sig} {I O K : Type} [DecidableEq I]
  (ag : Responsibility.OwnerMap S I) (G : Responsibility.Group I) (ε : Responsibility.Event O)
  [DecidablePred ε]

/-- **On the way one of the group's acts makes the undesired outcomes certain.**

* `[DecidableEq I]`, `[DecidablePred ε]`: equality in `I` can be decided; it can be decided whether
  `ε` holds
* `p`: a path in the tree
* `S`, `I`, `O`, `K`: the labels, the players, the outcomes and the scalars (implicit)
* `ag`, `G`: the owners of the labels and the group
* `ε`: the undesired outcomes, a decidable set
* `t`: the tree (implicit), `p`: a position of it

The result is a truth value: what variant 0 reads. -/
def settles {t : GTree S O K} (p : Path t) : Bool :=
  p.prefixes.any fun x =>
    x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε

/-- the first step of the way.

* `[DecidableEq I]`, `[DecidablePred ε]`: equality in `I` can be decided; it can be decided whether
  `ε` holds
* `s`: a step in the tree
* `p`: a path from the target of the step
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`: as in `settles`
* `t`: the tree (implicit), `s`, `p`: a step and the way on

The result is the equation. -/
theorem settles_cons {t : GTree S O K} (s : Step t) (p : Path s.target) :
    settles ag G ε (.cons s p) =
      ((t.isGdec ag G && s.target.certain ε && !t.certain ε) || settles ag G ε p) := by
  simp only [settles, Path.prefixes, List.any_cons, List.any_map]
  rfl

omit [DecidableEq I] in
/-- what is certain in the tree in which the members move: what is certain after every act that
they can carry out.

* `[DecidablePred ε]`: it can be decided whether `ε` holds
* `S`, `O`, `K`, `ε`: as in `settles`
* `A`: the acts of the player (implicit)
* `u`: what follows each act of the player
* `m`: how the acts are carried out

The result is the equivalence. -/
theorem certain_tree {A : Type} (u : A → GTree S O K) (m : Relay S A) :
    (m.tree u).certain ε = true ↔ ∀ b, Nonempty (Relay.Way m b) → (u b).certain ε = true := by
  induction m with
  | done b =>
    refine ⟨fun h b' ⟨w⟩ => ?_, fun h => h b ⟨.done b⟩⟩
    cases w
    exact h
  | move z next ih =>
    simp only [Relay.tree, GTree.certain, List.all_eq_true]
    refine ⟨fun h b ⟨w⟩ => ?_, fun h a _ => (ih a).2 fun b ⟨w⟩ => h b ⟨.move a w⟩⟩
    cases w with
    | move a w => exact (ih a).1 (h a (Responsibility.Ix.mem_elems _ a)) b ⟨w⟩

/-- along the moves of members: they settle the matter exactly if it is settled after them and not
before.

* `[DecidableEq I]`, `[DecidablePred ε]`: equality in `I` can be decided; it can be decided whether
  `ε` holds
* `w`: a way through the move
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`: as in `settles`
* `A`: the acts of the player (implicit)
* `u`: what follows each act of the player
* `m`, `b`: how the acts are carried out, and the act of the player (implicit), `w`: the way
* `q`: the position after the act

The result is the pair of cases: all these moves are the group's, or none is. -/
theorem settles_path {A : Type} (u : A → GTree S O K) {m : Relay S A} {b : A}
    (w : Relay.Way m b) (q : Path (u b)) :
    ((∀ y, m.Has y → ag y ∈ G) → settles ag G ε (w.path u q) =
        (((u b).certain ε && !(m.tree u).certain ε) || settles ag G ε q)) ∧
      ((∀ y, m.Has y → ag y ∉ G) → settles ag G ε (w.path u q) = settles ag G ε q) := by
  induction w with
  | done b =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    show _ = (((u b).certain ε && !(u b).certain ε) || _)
    rw [Bool.and_not_self, Bool.false_or]
    rfl
  | @move z next b a w ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e := (ih q).1 fun y hy => h y (Or.inr ⟨a, hy⟩)
      have h1 : ((Relay.move z next).tree u).certain ε = true →
          ((next a).tree u).certain ε = true := fun hc =>
        (certain_tree ε u _).2 fun b' ⟨w'⟩ => (certain_tree ε u _).1 hc b' ⟨.move a w'⟩
      have h2 : ((next a).tree u).certain ε = true → (u b).certain ε = true := fun hc =>
        (certain_tree ε u _).1 hc b ⟨w⟩
      refine (settles_cons ag G ε (t := (Relay.move z next).tree u) (.dec a) (w.path u q)).trans ?_
      have hz : ((Relay.move z next).tree u).isGdec ag G = true := decide_eq_true (h z (Or.inl rfl))
      rw [hz]
      refine (congrArg (fun k => (true && ((next a).tree u).certain ε &&
        !((Relay.move z next).tree u).certain ε) || k) e).trans ?_
      revert h1 h2
      cases ((Relay.move z next).tree u).certain ε <;> cases ((next a).tree u).certain ε <;>
        cases (u b).certain ε <;> simp
    · have e := (ih q).2 fun y hy => h y (Or.inr ⟨a, hy⟩)
      refine (settles_cons ag G ε (t := (Relay.move z next).tree u) (.dec a) (w.path u q)).trans ?_
      have hz : ((Relay.move z next).tree u).isGdec ag G = false :=
        decide_eq_false (h z (Or.inl rfl))
      rw [hz]
      exact e

end Sure

section Compare

variable {S S' : Responsibility.Sig} {O O' K I I' : Type} [DecidableEq I] [DecidableEq I']
  {c : ∀ y, Relay S (S'.Act y)} {ag : Responsibility.OwnerMap S I} {G : Responsibility.Group I}
  {ag' : Responsibility.OwnerMap S' I'} {C : Responsibility.Group I'}

omit [DecidableEq I] [DecidableEq I'] in
/-- what is certain for the members is what is certain for the player.

* `[DecidablePred ε]`: it can be decided whether `ε` holds
* `t`: the second tree
* `ways`: `∀ (y : S'.Y) (b : S'.Act y), Nonempty ((c y).Way b)`
* `S`, `S'`, `O`, `O'`, `K`: the labels, the outcomes and the scalars of the two models (implicit)
* `c`: how the acts are carried out (implicit), `ways`: every act can be carried out
* `g`, `ε`: the outcomes of the finer model and the undesired ones, a decidable set
* the unnamed argument: a tree of the coarser model

The result is the equation. -/
theorem certain_carried (ways : ∀ y b, Nonempty ((c y).Way b)) (g : O' → O)
    (ε : Responsibility.Event O) [DecidablePred ε] :
    ∀ t : GTree S' O' K, (carried c g t).certain ε = t.certain fun o => ε (g o)
  | .outcome _ => rfl
  | .decision y t => by
      rw [Bool.eq_iff_iff]
      refine (certain_tree ε _ (c y)).trans ?_
      simp only [GTree.certain, List.all_eq_true]
      exact ⟨fun h b _ => (certain_carried ways g ε (t b)) ▸ h b (ways y b), fun h b _ =>
        (certain_carried ways g ε (t b)).trans (h b (Responsibility.Ix.mem_elems _ b))⟩
  | .ambiguity ι t => by
      show (ι.elems.all fun i => _) = ι.elems.all fun i => _
      exact congrArg _ (funext fun i => certain_carried ways g ε (t i))
  | .chance ι p t => by
      show (ι.elems.all fun i => _) = ι.elems.all fun i => _
      exact congrArg _ (funext fun i => certain_carried ways g ε (t i))

/-- the player settles the matter on a play exactly if its members do on theirs.

* `[DecidableEq I]`, `[DecidableEq I']`, `[DecidablePred ε]`: equality in `I` can be decided;
  equality in `I'` can be decided; it can be decided whether `ε` holds
* `ag`: who decides at each node (implicit)
* `G`, `C`: a group of players (implicit)
* `ag'`: who decides at each node of the second tree (implicit)
* `t`: the second tree (implicit)
* `q`: a path in the tree
* `h`: `Entity.OwnersFit c ag G ag' C`
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`: the two models (implicit)
* `c`: how the acts are carried out, `ag`, `G`, `ag'`, `C`: the owners and the groups (implicit),
  `h`: they fit
* `g`, `ε`: the outcomes of the finer model and the undesired ones, a decidable set
* `ways`: a way to carry out every act
* the unnamed arguments: a tree of the coarser model (implicit) and a position of it

The result is the equation. -/
theorem settles_play (h : OwnersFit c ag G ag' C) (g : O' → O) (ε : Responsibility.Event O)
    [DecidablePred ε] (ways : ∀ y b, (c y).Way b) : ∀ {t : GTree S' O' K} (q : Path t),
    settles ag G ε (play c g ways q) = settles ag' C (fun o => ε (g o)) q
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision y t, .cons (.dec b) q => by
      have e := settles_play h g ε ways q
      have hw : ∀ y b, Nonempty ((c y).Way b) := fun y b => ⟨ways y b⟩
      have k := settles_path ag G ε (fun b => carried c g (t b)) (ways y b) (play c g ways q)
      refine Eq.trans ?_ (settles_cons ag' C (fun o => ε (g o)) (.dec b) q).symm
      by_cases hy : ag' y ∈ C
      · refine (k.1 fun z hz => (h y z hz).2 hy).trans ?_
        have h1 : (GTree.decision y t).isGdec ag' C = true := decide_eq_true hy
        rw [h1, Bool.true_and]
        exact congrArg₂ (· || ·) (congrArg₂ (fun a b => a && !b) (certain_carried hw g ε (t b))
          (certain_carried hw g ε (.decision y t))) e
      · refine (k.2 fun z hz hG => hy ((h y z hz).1 hG)).trans ?_
        have h1 : (GTree.decision y t).isGdec ag' C = false := decide_eq_false hy
        rw [h1, Bool.false_and, Bool.false_and, Bool.false_or]
        exact e
  | .ambiguity _ t, .cons (.amb i) q => by
      refine (settles_cons ag G ε (t := carried c g (.ambiguity _ t)) (.amb i) _).trans ?_
      exact (Bool.false_or _).trans ((settles_play h g ε ways q).trans
        ((settles_cons ag' C (fun o => ε (g o)) (.amb i) q).trans (Bool.false_or _)).symm)
  | .chance _ p t, .cons (.chn i) q => by
      refine (settles_cons ag G ε (t := carried c g (.chance _ p t)) (.chn i) _).trans ?_
      exact (Bool.false_or _).trans ((settles_play h g ε ways q).trans
        ((settles_cons ag' C (fun o => ε (g o)) (.chn i) q).trans (Bool.false_or _)).symm)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Variant 0: the degree of the player is the group degree of its members, whatever they know**,
for any number of moves in place of one. The members may know as much as the player or less, in any
way.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `q`: a path in the tree
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`, `c`, `ag`, `G`, `ag'`, `C`, `h`, `g`, `ε`: as in
  `settles_play`
* `ways`: a way to carry out every act
* `T`: the tree of the player (implicit), `q`: a play or another position

The result is the equation of the backward degrees; the library sets the forward ones to 0. -/
theorem degree_carried_clbodm (h : OwnersFit c ag G ag' C) (g : O' → O)
    (ε : Responsibility.Event O) [DecidablePred ε] (ways : ∀ y b, (c y).Way b)
    {T : GTree S' O' K} (q : Path T) :
    (Responsibility.clbodm K).Rb S' ag' T (fun o => ε (g o)) C q =
      (Responsibility.clbodm K).Rb S ag (carried c g T) ε G (play c g ways q) :=
  congrArg (fun b : Bool => if b then (1 : K) else 0) (settles_play h g ε ways q).symm

/-! ### Only the information differs -/

omit [LinearOrder K] [IsStrictOrderedRing K] [Field K] [DecidableEq I] [DecidableEq I'] in
/-- what is certain does not depend on the labels.

* `[DecidablePred ε]`: it can be decided whether `ε` holds
* `t`: the second tree
* `S`, `S'`, `O`, `K`: the labels, the outcomes and the scalars (implicit)
* `φ`: the map of the labels
* `ε`: the undesired outcomes, a decidable set
* the unnamed argument: a tree

The result is the equation. -/
theorem certain_relabel (φ : Responsibility.SigHom S' S) (ε : Responsibility.Event O)
    [DecidablePred ε] : ∀ t : GTree S' O K, (t.relabel φ).certain ε = t.certain ε
  | .outcome _ => rfl
  | .decision y t => by
      rw [Bool.eq_iff_iff]
      simp only [GTree.relabel, GTree.certain, List.all_eq_true]
      refine ⟨fun h b _ => ?_, fun h b _ => (certain_relabel φ ε _).trans
        (h _ (Responsibility.Ix.mem_elems _ _))⟩
      have := h (φ.act b) (Responsibility.Ix.mem_elems _ _)
      rwa [φ.actBack_act, certain_relabel φ ε] at this
  | .ambiguity ι t => by
      show (ι.elems.all fun i => _) = ι.elems.all fun i => _
      exact congrArg _ (funext fun i => certain_relabel φ ε (t i))
  | .chance ι p t => by
      show (ι.elems.all fun i => _) = ι.elems.all fun i => _
      exact congrArg _ (funext fun i => certain_relabel φ ε (t i))

omit [LinearOrder K] [IsStrictOrderedRing K] [Field K] in
/-- the labels do not matter for who settles the matter.

* `[DecidableEq I]`, `[DecidableEq I']`, `[DecidablePred ε]`: equality in `I` can be decided;
  equality in `I'` can be decided; it can be decided whether `ε` holds
* `t`: the second tree (implicit)
* `q`: an element of `Responsibility.Path (Responsibility.GTree.relabel φ t)`
* `h`: `∀ (y : S'.Y), ag (φ.f y) ∈ G ↔ ag' y ∈ C`
* `S`, `S'`, `O`, `K`, `I`, `I'`, `ag`, `G`, `ag'`, `C`: the labels, the outcomes, the scalars, the
  players, the owners and the groups (implicit)
* `φ`: the map of the labels, `h`: a move is the one group's exactly if it is the other's
* `ε`: the undesired outcomes, a decidable set
* the unnamed arguments: a tree (implicit) and a position of the tree with the new labels

The result is the equation. -/
theorem settles_relabel (φ : Responsibility.SigHom S' S) (h : ∀ y, ag (φ.f y) ∈ G ↔ ag' y ∈ C)
    (ε : Responsibility.Event O) [DecidablePred ε] :
    ∀ {t : GTree S' O K} (q : Path (t.relabel φ)),
      settles ag G ε q = settles ag' C ε (q.relabelBack φ)
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision y t, .cons (.dec b) q => by
      refine (settles_cons ag G ε (t := (GTree.decision y t).relabel φ) (.dec b) q).trans
        (Eq.trans ?_ (settles_cons ag' C ε (t := .decision y t) (.dec (φ.actBack b))
          (q.relabelBack φ)).symm)
      refine congrArg₂ (· || ·) (congrArg₂ (· && !·) (congrArg₂ (· && ·) ?_ ?_) ?_)
        (settles_relabel φ h ε q)
      · exact Bool.decide_congr (h y)
      · exact certain_relabel φ ε (t (φ.actBack b))
      · exact certain_relabel φ ε (.decision y t)
  | .ambiguity _ t, .cons (.amb i) q => by
      refine (settles_cons ag G ε (t := (GTree.ambiguity _ t).relabel φ) (.amb i) q).trans ?_
      exact (Bool.false_or _).trans ((settles_relabel φ h ε q).trans
        ((settles_cons ag' C ε (t := .ambiguity _ t) (.amb i) (q.relabelBack φ)).trans
          (Bool.false_or _)).symm)
  | .chance _ p t, .cons (.chn i) q => by
      refine (settles_cons ag G ε (t := (GTree.chance _ p t).relabel φ) (.chn i) q).trans ?_
      exact (Bool.false_or _).trans ((settles_relabel φ h ε q).trans
        ((settles_cons ag' C ε (t := .chance _ p t) (.chn i) (q.relabelBack φ)).trans
          (Bool.false_or _)).symm)

/-- **Variant 0: the information does not matter.** The player and its members move at the same
nodes with the same acts, and the information of the player refines that of its members in any way:
the map of the labels sends every information set of the player to the one of the members that
contains it, and need not be one to one.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `S`, `S'`, `O`, `K`, `I`, `I'`, `ag`, `G`, `ag'`, `C`, `φ`, `h`, `ε`: as in `settles_relabel`
* `T`: the tree of the player (implicit)
* `q`: a position of the tree of the members

The result is the equation of the backward degrees; the library sets the forward ones to 0. -/
theorem degree_relabel_clbodm (φ : Responsibility.SigHom S' S)
    (h : ∀ y, ag (φ.f y) ∈ G ↔ ag' y ∈ C) (ε : Responsibility.Event O) [DecidablePred ε]
    {T : GTree S' O K} (q : Path (T.relabel φ)) :
    (Responsibility.clbodm K).Rb S ag (T.relabel φ) ε G q =
      (Responsibility.clbodm K).Rb S' ag' T ε C (q.relabelBack φ) :=
  congrArg (fun b : Bool => if b then (1 : K) else 0) (settles_relabel φ h ε q)

end Compare

end Entity

end SafeAgents
