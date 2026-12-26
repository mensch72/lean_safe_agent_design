import Trial.Levels.EntityRelayRaise
import Trial.Levels.EntityResp

/-!
# When members cover the plans of their player; one move in place of two (trial, for review)

Plan task 6.6, second round.

* **`covers_of_separate`**: every plan of the player is what some plans of its members amount to
  (`Covers`) if every member knows at each of its moves all that the player knows at the move
  that this one helps to carry out: no information set of a member serves two of the player. What
  the other members have done just before need not be known.
* **`degree_oneMove_odquws_le`**, `degree_oneMove_odquws_eq_iff`: the relation of the library's
  axiom (IND), one move in place of two that follow each other, is a case (`carried_ind`). So for
  **variant 3** the player's degree is **at most** the group degree of its members in every tree,
  and equal exactly if for each act on the play one scenario shows the greatest risk of both moves.
  The first round had this for the variants 0 and 1 and for the main measure (`degree_oneMove`,
  `degree_oneMove_le`) and for variant 3 one example with 1 against 2 (`oneMove_odquws`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Technical
definitions: `Relay.Once`, `Relay.Way.fill`, `afterFirst`, `oneMove`, `oneMoveWays`.
-/

namespace SafeAgents

open Responsibility (GTree Path Res Step Ctx IND)

namespace Entity

/-! ### The members cover the plans of their player -/

section Covers

variable {S S' : Responsibility.Sig} {O K : Type}

/-- **Nobody is asked twice**: no label comes twice on a way.

* `A`: the acts of the player (implicit)
* `S`: the labels of the members' moves (implicit), `A`: the acts of the player (implicit)
* the unnamed argument: how the acts are carried out

The result is a proposition. -/
def Relay.Once {A : Type} : Relay S A → Prop
  | .done _ => True
  | .move z next => ∀ a, ¬ (next a).Has z ∧ (next a).Once

/-- plans that follow a way.

* `S`, `A`: as in `Relay.Once` (implicit)
* `σ`: the plans that are kept at all other moves
* `m`, `b`: how the acts are carried out, and the act of the player (implicit)
* the unnamed argument: the way

The result is the plans. -/
def Relay.Way.fill {A : Type} (σ : Responsibility.Profile S) :
    {m : Relay S A} → {b : A} → Relay.Way m b → Responsibility.Profile S
  | _, _, .done _ => σ
  | _, _, .move (z := z) a w => Function.update (w.fill σ) z a

/-- the act that plans amount to reads the plans at the moves of the relay only.

* `h`: `∀ (z : S.Y), Entity.Relay.Has z m → σ z = σ' z`
* `S`, `A`: as in `Relay.Once` (implicit)
* `σ`, `σ'`: the plans (implicit)
* `m`: how the acts are carried out, `h`: the plans agree at its moves

The result is the equation. -/
theorem Relay.act_congr {A : Type} {σ σ' : Responsibility.Profile S} (m : Relay S A)
    (h : ∀ z, m.Has z → σ z = σ' z) : m.act σ = m.act σ' := by
  induction m with
  | done b => rfl
  | move z next ih =>
    simp only [Relay.act]
    rw [h z (Or.inl rfl)]
    exact ih _ fun y hy => h y (Or.inr ⟨_, hy⟩)

/-- the plans that follow a way amount to its act.

* `w`: a way through the move
* `S`, `A`: as in `Relay.Once` (implicit)
* `σ`: the plans that are kept at all other moves
* `m`, `b`: how the acts are carried out, and the act of the player (implicit), `w`: the way
* `h`: nobody is asked twice

The result is the equation. -/
theorem Relay.Way.act_fill {A : Type} (σ : Responsibility.Profile S) {m : Relay S A} {b : A}
    (w : Relay.Way m b) (h : m.Once) : m.act (w.fill σ) = b := by
  induction w with
  | done b => rfl
  | @move z next b a w ih =>
    simp only [Relay.act, Relay.Way.fill, Function.update_self]
    refine Eq.trans (Relay.act_congr _ fun y hy => ?_) (ih (h a).2)
    exact Function.update_of_ne (fun e : y = z => (h a).1 (e ▸ hy)) _ _

/-- **The members cover the plans of their player** if at each move they know all that the player
knows: no information set of a member serves two information sets of the player.

* `ways`: an element of `(y : S'.Y) → (b : S'.Act y) → (c y).Way b`
* `S`, `S'`: the labels of the finer and of the coarser model (implicit)
* `O`, `K`: the outcomes and the scalars (implicit)
* `c`: how the acts are carried out (implicit), `ways`: a way to carry out every act
* `T`: the tree of the player (implicit)
* `h1`: nobody is asked twice for one act
* `h2`: two moves of the player that share a move of a member are one

The result is `Covers`. -/
theorem covers_of_separate {c : ∀ y, Relay S (S'.Act y)} (ways : ∀ y b, (c y).Way b)
    {T : GTree S' O K} (h1 : ∀ y, Responsibility.Occ y T → (c y).Once)
    (h2 : ∀ y y' z, Responsibility.Occ y T → Responsibility.Occ y' T → (c y).Has z →
      (c y').Has z → y = y') : Covers c T := by
  classical
  intro σ'
  refine ⟨fun z => if h : ∃ y, Responsibility.Occ y T ∧ (c y).Has z then
    (ways h.choose (σ' h.choose)).fill S.defaultProfile z else S.defaultProfile z, fun y hy => ?_⟩
  refine Eq.trans (Relay.act_congr (c y) fun z hz => ?_)
    ((ways y (σ' y)).act_fill S.defaultProfile (h1 y hy))
  have h : ∃ y, Responsibility.Occ y T ∧ (c y).Has z := ⟨y, hy, hz⟩
  have e : h.choose = y := h2 _ _ z h.choose_spec.1 hy h.choose_spec.2 hz
  rw [dite_eq_left h]
  exact congrArg (fun y => (ways y (σ' y)).fill S.defaultProfile z) e

end Covers

/-! ### One move in place of two: the library's relation -/

section One

variable {S : Responsibility.Sig} {O K : Type} (y' : S.Y) (ι : Responsibility.Ix)

/-- what follows the first of the two moves: the second one, or the end of the matter.

* `y'`: a decision node
* `S`: the labels of the other moves (implicit), with `y'`: that of the second of the two moves
* `ι`: the acts of the first move besides the one that leads to the second
* the unnamed argument: the act of the first move

The result is the relay of the moves that are left. -/
def afterFirst : Option ι.T →
    Relay (S.addLabel (.opt ι)) (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act none)
  | none => .move (S := S.addLabel (.opt ι)) (some y') fun b => .done (Sum.inl b)
  | some i => .done (Sum.inr i)

/-- how the merged move of the library's axiom (IND) is carried out: the first of the two moves
either leads to the second one or ends the matter. All other moves stay as they are.

* `y`: an element of `((S.addLabel ι.opt).addLabel ((S.act y').sum ι)).Y`
* `S`, `y'`, `ι`: as in `afterFirst`
* the unnamed argument: the label of a move of the player

The result is the relay of the members' moves. -/
def oneMove : ∀ y : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
    Relay (S.addLabel (.opt ι)) (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act y)
  | none => .move (S := S.addLabel (.opt ι)) none (afterFirst y' ι)
  | some y => .move y fun a => .done a

/-- the way to carry out each act of the player.

* `y`: an element of `((S.addLabel ι.opt).addLabel ((S.act y').sum ι)).Y`
* `b`: an element of `((S.addLabel ι.opt).addLabel ((S.act y').sum ι)).Act y`
* `S`, `y'`, `ι`: as in `afterFirst`
* the unnamed arguments: the label of a move of the player and the act

The result is the way. -/
def oneMoveWays : ∀ (y : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y)
    (b : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act y), (oneMove y' ι y).Way b
  | none, .inl b => .move (S := S.addLabel (.opt ι)) (z := none) (next := afterFirst y' ι) none
      (.move (S := S.addLabel (.opt ι)) (z := some y') (next := fun b => .done (Sum.inl b)) b
        (.done _))
  | none, .inr i => .move (S := S.addLabel (.opt ι)) (z := none) (next := afterFirst y' ι) (some i)
      (.done _)
  | some y, b => .move (S := S.addLabel (.opt ι)) (z := y) (next := fun a => .done a) b (.done _)

/-- a part of the tree in which nothing is merged is as before.

* `t`: the tree with the labels
* `S`, `O`, `K`, `y'`, `ι`: as in `carried_ind`
* the unnamed argument: a tree of the finer model

The result is the equation. -/
theorem carried_relabel : ∀ t : GTree (S.addLabel (.opt ι)) O K,
    carried (oneMove y' ι) id (t.relabel ((S.addLabel (.opt ι)).addLabelHom _)) = t
  | .outcome _ => rfl
  | .decision y t => congrArg (GTree.decision y) (funext fun a => carried_relabel (t a))
  | .ambiguity ι t => congrArg (GTree.ambiguity ι) (funext fun i => carried_relabel (t i))
  | .chance ι p t => congrArg (GTree.chance ι p) (funext fun i => carried_relabel (t i))

/-- **The library's relation (IND) is a case of `carried`**: the tree with two moves is what the
members do in place of the merged moves.

* `T`: the tree with the labels (implicit)
* `T'`: the tree with merged moves (implicit)
* `S`, `O`, `K`: the labels of the other moves, the outcomes and the scalars (implicit)
* `y'`, `ι`: as in `oneMove`
* the unnamed arguments: the trees with two moves and with one (implicit), and that the second
  comes from the first by merging

The result is the equation. -/
theorem carried_ind : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K},
    Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T' → carried (oneMove y' ι) id T' = T
  | _, _, .outcome _ => rfl
  | _, _, .here (.merge child' other) => by
      refine congrArg (GTree.decision (S := S.addLabel (.opt ι)) none) (funext fun a => ?_)
      cases a with
      | none =>
        exact congrArg (GTree.decision (S := S.addLabel (.opt ι)) (some y'))
          (funext fun b => carried_relabel y' ι (child' b))
      | some i => exact carried_relabel y' ι (other i)
  | _, _, .decision y h => congrArg (GTree.decision y) (funext fun a => carried_ind (h a))
  | _, _, .ambiguity ι h => congrArg (GTree.ambiguity ι) (funext fun i => carried_ind (h i))
  | _, _, .chance ι p h => congrArg (GTree.chance ι p) (funext fun i => carried_ind (h i))

variable {y' ι} {E M : Type} [DecidableEq E] [DecidableEq M] [Fintype M]
  {ag : Responsibility.OwnerMap (S.addLabel (.opt ι)) M} {a : M → E} {e : E}

omit [DecidableEq M] in
/-- the owners fit: the merged move is the player's, and the two moves are of those it acts for.

* `[DecidableEq E]`, `[Fintype M]`: equality in `E` can be decided; `M` is finite
* `S`, `y'`, `ι`: as in `oneMove` (implicit)
* `E`, `M`: the players of the coarser and of the finer model (implicit)
* `ag`, `a`, `e`: the owners in the finer model, the actor map and the player (implicit)
* `h1`, `h2`: it acts for the owners of both moves
* `C`: a group of players of the coarser model

The result is `OwnersFit`. -/
theorem ownersFit_oneMove (h1 : a (ag none) = e) (h2 : a (ag (some y')) = e)
    (C : Responsibility.Group E) : OwnersFit (oneMove y' ι) ag (behindGroup a C)
      (fun z : Option (Option S.Y) => z.elim e (a ∘ ag)) C := by
  have hm : ∀ m, m ∈ behindGroup a C ↔ a m ∈ C := fun m => by simp [behindGroup]
  rintro (_ | y) z hz
  · rcases hz with rfl | ⟨b, hb⟩
    · exact (hm _).trans (iff_of_eq (congrArg (· ∈ C) h1))
    · cases b with
      | none =>
        rcases hb with rfl | ⟨_, hb⟩
        · exact (hm _).trans (iff_of_eq (congrArg (· ∈ C) h2))
        · exact hb.elim
      | some i => exact hb.elim
  · rcases hz with rfl | ⟨_, hb⟩
    · exact hm _
    · exact hb.elim

omit [DecidableEq E] [DecidableEq M] [Fintype M] in
/-- the members cover the plans of their player if the two moves do not occur unmerged.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `S`, `O`, `K`, `y'`, `ι`: as in `carried_ind` (implicit)
* `T'`: the tree with merged moves (implicit)
* `c4`, `c5`: the first and the second of the two moves do not occur in it

The result is `Covers`. -/
theorem covers_oneMove [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
    (c4 : T'.countLabel (some none) = 0) (c5 : T'.countLabel (some (some y')) = 0) :
    Covers (oneMove y' ι) T' := by
  have n4 : ¬ Responsibility.Occ (some none) T' := fun h =>
    (Responsibility.occ_iff_countLabel_ne_zero _ _).1 h c4
  have n5 : ¬ Responsibility.Occ (some (some y')) T' := fun h =>
    (Responsibility.occ_iff_countLabel_ne_zero _ _).1 h c5
  have hs : ∀ (y : Option S.Y) z, (oneMove y' ι (some y)).Has z → z = y := by
    rintro y z (h | ⟨_, h⟩)
    · exact h
    · exact h.elim
  have hn : ∀ z, (oneMove y' ι none).Has z → z = none ∨ z = some y' := by
    rintro z (h | ⟨b, h⟩)
    · exact Or.inl h
    · cases b with
      | none =>
        rcases h with h | ⟨_, h⟩
        · exact Or.inr h
        · exact h.elim
      | some i => exact h.elim
  refine covers_of_separate (oneMoveWays y' ι) ?_ ?_
  · rintro (_ | y) -
    · rintro (_ | i)
      · refine ⟨?_, fun _ => ⟨fun h => h, trivial⟩⟩
        rintro (h | ⟨_, h⟩)
        · exact Option.some_ne_none _ h.symm
        · exact h
      · exact ⟨fun h => h, trivial⟩
    · exact fun _ => ⟨fun h => h, trivial⟩
  · rintro (_ | y₁) (_ | y₂) z o1 o2 z1 z2
    · rfl
    · obtain rfl := hs _ _ z2
      rcases hn _ z1 with rfl | rfl
      · exact (n4 o2).elim
      · exact (n5 o2).elim
    · obtain rfl := hs _ _ z1
      rcases hn _ z2 with rfl | rfl
      · exact (n4 o1).elim
      · exact (n5 o1).elim
    · exact congrArg some ((hs _ _ z1).symm.trans (hs _ _ z2))

omit [DecidableEq E] [DecidableEq M] [Fintype M] in
/-- the acts that carry out one act of the player, on a condition.

* `[Decidable p]`, `[Decidable q]`: it can be decided whether `p` holds; it can be decided whether
  `q` holds
* `h`: `p ↔ q`
* `S`, `y'`, `ι`: as in `oneMove` (implicit)
* `x`: the act of the player with its label
* `p`, `q`: the condition in two forms (implicit), `h`: they agree

The result is the equation. -/
theorem acts_ite (x : Σ y : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
    ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act y) {p q : Prop} [Decidable p]
    [Decidable q] (h : p ↔ q) : (if p then (oneMoveWays y' ι x.1 x.2).acts else []) =
      (if q then [x] else []).flatMap fun x => (oneMoveWays y' ι x.1 x.2).acts := by
  by_cases hq : q <;> simp [h, hq]

/-- the acts of the group on a play in a part of the tree in which nothing is merged.

* `[DecidableEq E]`, `[DecidableEq M]`, `[Fintype M]`: equality in `E` can be decided; equality in
  `M` can be decided; `M` is finite
* `t`: the tree with the labels (implicit)
* `S`, `O`, `K`, `y'`, `ι`, `E`, `M`, `ag`, `a`, `e`, `h1`, `h2`, `C`: as in `ownersFit_oneMove`
* the unnamed arguments: a tree of the finer model (implicit) and a play of it with the new labels

The result is the equation of the lists of acts. -/
theorem gHist_relabelled (h1 : a (ag none) = e) (h2 : a (ag (some y')) = e)
    (C : Responsibility.Group E) : ∀ {t : GTree (S.addLabel (.opt ι)) O K}
      (q : Path (t.relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)))),
      (q.relabelBack _).gHist ag (behindGroup a C) =
        (q.gHist (fun z : Option (Option S.Y) => z.elim e (a ∘ ag)) C).flatMap fun x =>
          (oneMoveWays y' ι x.1 x.2).acts
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision y t, .cons (.dec b) q => by
      have hb : ag y ∈ behindGroup a C ↔ a (ag y) ∈ C := by simp [behindGroup]
      refine (congrArg₂ (· ++ ·) ?_ (gHist_relabelled h1 h2 C q)).trans List.flatMap_append.symm
      exact acts_ite (y' := y') (ι := ι) ⟨some y, b⟩ hb
  | .ambiguity _ _, .cons (.amb _) q => gHist_relabelled h1 h2 C q
  | .chance _ _ _, .cons (.chn _) q => gHist_relabelled h1 h2 C q

/-- the acts of the group on a play with two moves are those that carry out the acts of the player.

* `[DecidableEq E]`, `[DecidableEq M]`, `[Fintype M]`: equality in `E` can be decided; equality in
  `M` can be decided; `M` is finite
* `T`: the tree with the labels (implicit)
* `T'`: the tree with merged moves (implicit)
* `q`: a play or another position of the coarser tree
* `S`, `O`, `K`, `y'`, `ι`, `E`, `M`, `ag`, `a`, `e`, `h1`, `h2`, `C`: as in `ownersFit_oneMove`
* the unnamed arguments: the two trees (implicit), how the second comes from the first, and a play
  of the second

The result is the equation of the lists of acts. -/
theorem gHist_oneMove (h1 : a (ag none) = e) (h2 : a (ag (some y')) = e)
    (C : Responsibility.Group E) : ∀ {T : GTree (S.addLabel (.opt ι)) O K}
      {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
      (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T') (q : Path T'),
      (h.back IND.bk q).gHist ag (behindGroup a C) =
        (q.gHist (fun z : Option (Option S.Y) => z.elim e (a ∘ ag)) C).flatMap fun x =>
          (oneMoveWays y' ι x.1 x.2).acts
  | _, _, .outcome _, .here => rfl
  | _, _, .here (.merge _ _), .here => rfl
  | _, _, .here (.merge _ _), .cons (.dec (.inl c)) q => by
      have b1 : ag none ∈ behindGroup a C ↔ e ∈ C := by simp [behindGroup, h1]
      have b2 : ag (some y') ∈ behindGroup a C ↔ e ∈ C := by simp [behindGroup, h2]
      refine Eq.trans ?_ ((congrArg₂ (· ++ ·) (acts_ite (y' := y')
        (ι := ι) ⟨none, .inl c⟩ (Iff.refl (e ∈ C)))
        (gHist_relabelled h1 h2 C q)).trans List.flatMap_append.symm)
      show (if ag none ∈ behindGroup a C then [_] else []) ++
        ((if ag (some y') ∈ behindGroup a C then [_] else []) ++ _) =
          (if e ∈ C then [_, _] else []) ++ _
      by_cases he : e ∈ C
      · rw [ite_eq_left (b1.2 he), ite_eq_left (b2.2 he), ite_eq_left he]
        rfl
      · rw [ite_eq_right fun h => he (b1.1 h), ite_eq_right fun h => he (b2.1 h), ite_eq_right he]
        rfl
  | _, _, .here (.merge _ _), .cons (.dec (.inr i)) q => by
      have b1 : ag none ∈ behindGroup a C ↔ e ∈ C := by simp [behindGroup, h1]
      refine (congrArg₂ (· ++ ·) ?_ (gHist_relabelled h1 h2 C q)).trans List.flatMap_append.symm
      exact acts_ite (y' := y') (ι := ι) ⟨none, .inr i⟩ b1
  | _, _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .decision y h, .cons (.dec b) q => by
      have hb : ag y ∈ behindGroup a C ↔ a (ag y) ∈ C := by simp [behindGroup]
      refine (congrArg₂ (· ++ ·) ?_ (gHist_oneMove h1 h2 C (h b) q)).trans
        List.flatMap_append.symm
      exact acts_ite (y' := y') (ι := ι) ⟨some y, b⟩ hb
  | _, _, .ambiguity _ h, .cons (.amb i) q => gHist_oneMove h1 h2 C (h i) q
  | _, _, .chance _ _ h, .cons (.chn i) q => gHist_oneMove h1 h2 C (h i) q

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {T : GTree (S.addLabel (.opt ι)) O K}
  {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}

/-- **Variant 3, one move in place of two: the degree of the player is at most the group degree of
its members**, in every tree.

* `[DecidableEq E]`, `[DecidableEq M]`, `[Fintype M]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`, `[DecidablePred ε]`: equality in `E` can be decided; equality in `M`
  can be decided; `M` is finite; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `h1`, `h2`, `hT'`: `a (ag none) = e`; `a (ag (some y')) = e`; `T'.WF`
* `K`, `E`, `M`, `O`: the scalars, the players of the coarser and of the finer model and the
  outcomes (implicit)
* `S`, `y'`, `ι`: the labels of the other moves, the second of the two moves and the other acts of
  the first one (implicit)
* `ag`, `a`, `e`: the owners in the finer model, the actor map and the player (implicit), `h1`,
  `h2`: it acts for the owners of both moves
* `T`, `T'`: the finer and the coarser tree (implicit), `hT'`: well formed, `h`: the second comes
  from the first by merging two consecutive moves
* `c4`, `c5`: the two moves do not occur unmerged in the coarser tree
* `ε`, `C`: the undesired outcomes and the group of players of the coarser model
* `q`: a play or another position of the coarser tree

The result is the inequality of the backward degrees. -/
theorem degree_oneMove_odquws_le (h1 : a (ag none) = e) (h2 : a (ag (some y')) = e)
    (hT' : T'.WF) (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T')
    (c4 : T'.countLabel (some none) = 0) (c5 : T'.countLabel (some (some y')) = 0)
    (ε : Responsibility.Event O) [DecidablePred ε] (C : Responsibility.Group E) (q : Path T') :
    (Responsibility.odquws (Responsibility.ownerInfos K)).Rb _
        (fun z : Option (Option S.Y) => z.elim e (a ∘ ag)) T' ε C q ≤
      (Responsibility.odquws (Responsibility.ownerInfos K)).Rb _ ag T ε (behindGroup a C)
        (h.back IND.bk q) := by
  have hf := ownersFit_oneMove (ι := ι) h1 h2 C
  have k := degree_carried_le hf id ε (oneMoveWays y' ι) (covers_oneMove c4 c5) hT' q
  rw [degree_eq_sum, degree_eq_sum, gHist_play hf, carried_ind y' ι h] at k
  rw [degree_eq_sum, degree_eq_sum, gHist_oneMove h1 h2 C h q]
  exact k

/-- **When the two degrees are equal**: exactly if for each act of the player on the play one node
and one scenario show the greatest risk of each of the moves that carry it out. For a merged act
these are two moves; for any other act it is one.

* all arguments: as in `degree_oneMove_odquws_le`

* `O`, `K`, `E`, `M`: the outcomes, the scalars, the players of the coarser model, the players of
  the finer model (implicit)
* `[DecidableEq E]`, `[DecidableEq M]`, `[Fintype M]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`, `[DecidablePred ε]`: equality in `E` can be decided; equality in `M`
  can be decided; `M` is finite; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `S`: an element of `Responsibility.Sig`
* `y'`: a decision node (implicit)
* `ι`: the index of the variant (implicit)
* `ag`: who decides at each node (implicit)
* `a`: what each member decides at (implicit)
* `e`: an event (implicit)
* `T`: the tree with the labels (implicit)
* `T'`: the tree with merged moves (implicit)
* `ε`: the event
* `C`: a group of players of the coarser model
* `q`: a play or another position of the coarser tree
* `h1`, `h2`, `hT'`, `c4`: `a (ag none) = e`; `a (ag (some y')) = e`; `T'.WF`;
  `Responsibility.GTree.countLabel (some none) T' = 0`
* `c5`: `Responsibility.GTree.countLabel (some (some y')) T' = 0`

The result is the equivalence, for the backward degrees. -/
theorem degree_oneMove_odquws_eq_iff (h1 : a (ag none) = e) (h2 : a (ag (some y')) = e)
    (hT' : T'.WF) (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (IND y' ι) T T')
    (c4 : T'.countLabel (some none) = 0) (c5 : T'.countLabel (some (some y')) = 0)
    (ε : Responsibility.Event O) [DecidablePred ε] (C : Responsibility.Group E) (q : Path T') :
    (Responsibility.odquws (Responsibility.ownerInfos K)).Rb _
          (fun z : Option (Option S.Y) => z.elim e (a ∘ ag)) T' ε C q =
        (Responsibility.odquws (Responsibility.ownerInfos K)).Rb _ ag T ε (behindGroup a C)
          (h.back IND.bk q) ↔
      ∀ x ∈ q.gHist (fun z : Option (Option S.Y) => z.elim e (a ∘ ag)) C,
        OneScenario (oneMove y' ι) id ag (behindGroup a C) ε (oneMoveWays y' ι) T' x := by
  have hf := ownersFit_oneMove (ι := ι) h1 h2 C
  have k := degree_carried_eq_iff hf id ε (oneMoveWays y' ι) (covers_oneMove c4 c5) hT' q
  rw [degree_eq_sum, degree_eq_sum, gHist_play hf, carried_ind y' ι h] at k
  rw [degree_eq_sum, degree_eq_sum, gHist_oneMove h1 h2 C h q]
  exact k

end One

end Entity

end SafeAgents
