import Responsibility.RF
import Responsibility.Results.Prop2

/-!
# A player that acts for a group as one: its tree and the tree of its members (trial, for review)

Plan task 6.6, second round. The tree of the coarser model has one player where the finer one has
its members. How do the two trees belong together? Every act of the player is carried out by moves
of its members:

* `Relay`: the moves of members that stand for one move of the player, as a finite tree at whose
  ends the acts of the player stand. One member may move or several, one after the other; a later
  one may see what an earlier one did, or not; who moves may depend on what was done.
* `carried c g T`: **the tree of the members**, if `T` is the tree of the player and `c` says, for
  every information set of the player, how its acts are carried out. The labels of the members'
  moves are read off the label of the player. So the members know at most what the player knows and
  what was done since, and they may know less: two information sets of the player may lead to the
  same label of a member. This covers the second and the third step of `EntityResp.lean` at once.
* `planOf c σ`: the plan of the player that plans `σ` of the members amount to; **`Covers c T`**:
  every plan of the player is of this form, as far as it matters in its tree. Then the members can
  together do whatever their player can do, each with its own information (the reading (u) of
  `NoOverstate` in `Entity.lean`, for sure behaviour).
* **`like_carried`**: the likelihood of the undesired outcomes under plans of the members is that
  under the plan of the player.
* `Relay.Way`: one way to carry out an act; `play`: the play of the members for a play of the
  player; `gHist_play`: the acts on it.

The degrees of responsibility of the two trees are compared in `EntityRelaySure.lean` (variant 0),
`EntityRelayRaise.lean` (variant 1) and `EntityRelayRisk.lean` (variant 3).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Relay`, `carried`, `planOf`, `Covers`.
-/

namespace SafeAgents

open Responsibility (GTree Path Res Step like)

namespace Entity

/-! ### The moves of members that stand for one move of the player -/

/-- **How the members carry out the acts of their player**: a finite tree of moves of members, at
whose ends stand the acts of the player that the moves amount to.

* `S`: the labels of the members' moves, with their acts
* `A`: the acts of the player

The result is the type of such trees. -/
inductive Relay (S : Responsibility.Sig) (A : Type) : Type
  /-- all have moved.

  * `b`: the act of the player that has been carried out -/
  | done (b : A) : Relay S A
  /-- a member moves.

  * `z`: the label of its move
  * `next`: what follows each of its acts -/
  | move (z : S.Y) (next : S.Act z → Relay S A) : Relay S A

namespace Relay

variable {S : Responsibility.Sig} {A O K : Type}

/-- **The act of the player that plans of the members amount to.**

* `S`, `A`: the labels of the members and the acts of the player (implicit)
* `σ`: the plans of the members
* the unnamed argument: how the acts are carried out

The result is an act of the player. -/
def act (σ : Responsibility.Profile S) : Relay S A → A
  | .done b => b
  | .move z next => (next (σ z)).act σ

/-- the label occurs among the moves.

* `S`, `A`: the labels of the members and the acts of the player (implicit)
* `y`: the label
* the unnamed argument: how the acts are carried out

The result is a proposition. -/
def Has (y : S.Y) : Relay S A → Prop
  | .done _ => False
  | .move z next => y = z ∨ ∃ a, (next a).Has y

/-- **The tree in which the members move**, given what follows each act of the player.

* `S`, `A`, `O`, `K`: the labels, the acts of the player, the outcomes and the scalars (implicit)
* `u`: what follows each act of the player
* the unnamed argument: how the acts are carried out

The result is a tree of the library. -/
def tree (u : A → GTree S O K) : Relay S A → GTree S O K
  | .done b => u b
  | .move z next => .decision z fun a => (next a).tree u

/-- a way to resolve what is ambiguous in the tree of the members.

* `m`: how the acts are carried out
* `S`, `A`, `O`, `K`: as in `tree` (implicit)
* `u`: what follows each act of the player
* `r`: a resolution of what is ambiguous there
* the unnamed argument: how the acts are carried out

The result is a resolution of `tree`. -/
def res (u : A → GTree S O K) (r : ∀ b, Res (u b)) : (m : Relay S A) → Res (m.tree u)
  | .done b => r b
  | .move _ next => fun a => (next a).res u r

/-- **One way to carry out an act**: the acts of the members, one after the other.

* `S`, `A`: the labels of the members and the acts of the player (implicit)
* the unnamed arguments: how the acts are carried out, and the act of the player

The result is the type of the ways that end in this act. -/
inductive Way : Relay S A → A → Type
  /-- nobody has to move any more.

  * `b`: the act of the player -/
  | done (b : A) : Way (.done b) b
  /-- one member acts, and the others go on.

  * `z`, `next`: the label of its move and what follows each act (implicit)
  * `b`: the act of the player (implicit)
  * `a`: the act of the member
  * `w`: the way on -/
  | move {z : S.Y} {next : S.Act z → Relay S A} {b : A} (a : S.Act z) (w : Way (next a) b) :
      Way (.move z next) b

/-- the acts of the members on a way, with the labels of their moves.

* `S`, `A`: the labels of the members and the acts of the player (implicit)
* `m`, `b`: how the acts are carried out, and the act of the player (implicit)
* the unnamed argument: the way

The result is a list, in the order of the moves. -/
def Way.acts : {m : Relay S A} → {b : A} → Way m b → List (Σ y : S.Y, S.Act y)
  | _, _, .done _ => []
  | _, _, .move (z := z) a w => ⟨z, a⟩ :: w.acts

/-- a position after an act of the player, seen in the tree of the members.

* `S`, `A`, `O`, `K`: as in `tree` (implicit)
* `u`: what follows each act of the player
* `m`, `b`: how the acts are carried out, and the act of the player (implicit)
* the unnamed arguments: the way, and the position after the act

The result is a position of the tree of the members. -/
def Way.path (u : A → GTree S O K) :
    {m : Relay S A} → {b : A} → Way m b → Path (u b) → Path (m.tree u)
  | _, _, .done _, q => q
  | _, _, .move a w, q => .cons (.dec a) (w.path u q)

variable {I : Type} [DecidableEq I] (ag : Responsibility.OwnerMap S I) (G : Responsibility.Group I)

/-- the label of a move on a way occurs among the moves.

* `x`: an element of `(y : S.Y) × S.Act y`
* `hx`: `x ∈ w.acts`
* `S`, `A`: the labels of the members and the acts of the player (implicit)
* `m`, `b`: how the acts are carried out, and the act of the player (implicit)
* `w`: the way, `x`: an act on it (implicit), `hx`: the membership

The result is the occurrence. -/
theorem Way.has {m : Relay S A} {b : A} (w : Way m b) {x : Σ y : S.Y, S.Act y}
    (hx : x ∈ w.acts) : m.Has x.1 := by
  induction w with
  | done b => cases hx
  | move a w ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ih h⟩

/-- the group's acts on a play that begins with the moves of members.

* `[DecidableEq I]`: equality in `I` can be decided
* `w`: a way through the move
* `S`, `A`, `O`, `K`: as in `tree` (implicit)
* `I`, `ag`, `G`: the members, the owners of the labels and the group
* `u`: what follows each act of the player
* `m`, `b`: how the acts are carried out, and the act of the player (implicit), `w`: the way
* `q`: the position after the act

The result is the pair of cases: all these moves are the group's, or none is. -/
theorem Way.gHist_path (u : A → GTree S O K) {m : Relay S A} {b : A} (w : Way m b)
    (q : Path (u b)) :
    ((∀ y, m.Has y → ag y ∈ G) → (w.path u q).gHist ag G = w.acts ++ q.gHist ag G) ∧
      ((∀ y, m.Has y → ag y ∉ G) → (w.path u q).gHist ag G = q.gHist ag G) := by
  induction w with
  | done b => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @move z next b a w ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e := (ih q).1 fun y hy => h y (Or.inr ⟨a, hy⟩)
      show (if ag z ∈ G then [(⟨z, a⟩ : Σ y : S.Y, S.Act y)] else []) ++ _ = _
      rw [ite_eq_left (h z (Or.inl rfl))]
      exact congrArg (List.cons _) e
    · have e := (ih q).2 fun y hy => h y (Or.inr ⟨a, hy⟩)
      show (if ag z ∈ G then [(⟨z, a⟩ : Σ y : S.Y, S.Act y)] else []) ++ _ = _
      rw [ite_eq_right (h z (Or.inl rfl))]
      exact e

variable [Field K] (ε : Responsibility.Event O) [DecidablePred ε]

/-- **the likelihood in the tree in which the members move** is that after the act of the player
that their plans amount to.

* `[DecidableEq I]`, `[Field K]`, `[DecidablePred ε]`: equality in `I` can be decided; `K` is a
  field; it can be decided whether `ε` holds
* `S`, `A`, `O`, `K`: as in `tree` (implicit)
* `I`, `ag`, `G`: the members, the owners of the labels and the group
* `ε`: the undesired outcomes, a decidable set
* `σ`, `τ`: the plans of the group and of the others
* `u`, `r`: what follows each act of the player, and a resolution of what is ambiguous there
* `m`: how the acts are carried out

The result is the pair of cases: all these moves are the group's, or none is. -/
theorem like_tree (σ τ : Responsibility.Profile S) (u : A → GTree S O K) (r : ∀ b, Res (u b))
    (m : Relay S A) :
    ((∀ y, m.Has y → ag y ∈ G) →
        like ag G ε σ τ (m.tree u) (m.res u r) = like ag G ε σ τ (u (m.act σ)) (r (m.act σ))) ∧
      ((∀ y, m.Has y → ag y ∉ G) →
        like ag G ε σ τ (m.tree u) (m.res u r) = like ag G ε σ τ (u (m.act τ)) (r (m.act τ))) := by
  induction m with
  | done b => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | move z next ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [tree, res, like]
      rw [ite_eq_left (h z (Or.inl rfl))]
      exact (ih (σ z)).1 fun y hy => h y (Or.inr ⟨_, hy⟩)
    · simp only [tree, res, like]
      rw [ite_eq_right (h z (Or.inl rfl))]
      exact (ih (τ z)).2 fun y hy => h y (Or.inr ⟨_, hy⟩)

end Relay

/-! ### The tree of the player and the tree of its members -/

variable {S S' : Responsibility.Sig} {O O' K : Type}

/-- **The tree of the members**: every act of a player of the coarser model is carried out by moves
of members.

* `S`, `S'`: the labels of the finer and of the coarser model (implicit)
* `O`, `O'`, `K`: the outcomes of the two models and the scalars (implicit)
* `c`: for every label of the coarser model, how its acts are carried out
* `g`: the outcome of the finer model for each one of the coarser
* the unnamed argument: the tree of the coarser model

The result is a tree of the finer model. -/
def carried (c : ∀ y, Relay S (S'.Act y)) (g : O' → O) : GTree S' O' K → GTree S O K
  | .outcome o => .outcome (g o)
  | .decision y t => (c y).tree fun b => carried c g (t b)
  | .ambiguity ι t => .ambiguity ι fun i => carried c g (t i)
  | .chance ι p t => .chance ι p fun i => carried c g (t i)

/-- a way to resolve what is ambiguous, seen in the tree of the members.

* `t`: the second tree
* `S`, `S'`, `O`, `O'`, `K`, `c`, `g`: as in `carried`
* the unnamed arguments: the tree of the coarser model and a resolution of it

The result is a resolution of `carried`. -/
def carriedRes (c : ∀ y, Relay S (S'.Act y)) (g : O' → O) :
    (t : GTree S' O' K) → Res t → Res (carried c g t)
  | .outcome _, _ => ()
  | .decision y t, r => (c y).res _ fun b => carriedRes c g (t b) (r b)
  | .ambiguity _ t, (i, r) => (i, fun j => carriedRes c g (t j) (r j))
  | .chance _ _ t, r => fun i => carriedRes c g (t i) (r i)

/-- **The plan of the players of the coarser model that plans of the members amount to.** If every
plan of the player is of this form, its members can together do what it can do.

* `S`, `S'`: the labels of the finer and of the coarser model (implicit)
* `c`: how the acts are carried out
* `σ`: the plans of the members

The result is a plan for every label of the coarser model. -/
def planOf (c : ∀ y, Relay S (S'.Act y)) (σ : Responsibility.Profile S) :
    Responsibility.Profile S' := fun y => (c y).act σ

/-- **The members cover the plans of their player**: every plan of the player is what some plans of
the members amount to, as far as it matters in the tree.

* `S`, `S'`: the labels of the finer and of the coarser model (implicit)
* `O`, `K`: the outcomes of the coarser model and the scalars (implicit)
* `c`: how the acts are carried out
* `T`: the tree of the player

The result is a proposition. -/
def Covers (c : ∀ y, Relay S (S'.Act y)) (T : GTree S' O K) : Prop :=
  ∀ σ' : Responsibility.Profile S', ∃ σ : Responsibility.Profile S,
    ∀ y, Responsibility.Occ y T → planOf c σ y = σ' y

variable {I I' : Type} [DecidableEq I] [DecidableEq I']

/-- **The owners fit**: the members who carry out an act of the group's are in the group, and the
others are not.

* `S`, `S'`, `I`, `I'`: the labels and the players of the finer and of the coarser model (implicit)
* `c`: how the acts are carried out
* `ag`, `G`: the owners and the group in the finer model
* `ag'`, `C`: the owners and the group in the coarser model

The result is a proposition. -/
def OwnersFit (c : ∀ y, Relay S (S'.Act y)) (ag : Responsibility.OwnerMap S I)
    (G : Responsibility.Group I) (ag' : Responsibility.OwnerMap S' I')
    (C : Responsibility.Group I') : Prop :=
  ∀ y z, (c y).Has z → (ag z ∈ G ↔ ag' y ∈ C)

section Like

variable [Field K] {c : ∀ y, Relay S (S'.Act y)}
  {ag : Responsibility.OwnerMap S I} {G : Responsibility.Group I}
  {ag' : Responsibility.OwnerMap S' I'} {C : Responsibility.Group I'}

/-- **The likelihood of the undesired outcomes under plans of the members is that under the plan of
the player that they amount to**, in the tree of the player.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[DecidablePred ε]`: equality in `I` can be
  decided; equality in `I'` can be decided; `K` is a field; it can be decided whether `ε` holds
* `t`: the second tree
* `r`: a resolution of the tree
* `h`: `Entity.OwnersFit c ag G ag' C`
* `S`, `S'`, `O`, `O'`, `K`: as in `carried` (implicit)
* `c`: how the acts are carried out (implicit), `h`: the owners fit
* `I`, `ag`, `G`, `I'`, `ag'`, `C`: the players, the owners and the group in the two models
  (implicit)
* `g`: the outcomes of the finer model
* `ε`: the undesired outcomes there, a decidable set
* `σ`, `τ`: the plans of the group's members and of the others
* the unnamed arguments: the tree of the coarser model and a resolution of it

The result is the equation. -/
theorem like_carried (h : OwnersFit c ag G ag' C) (g : O' → O) (ε : Responsibility.Event O)
    [DecidablePred ε] (σ τ : Responsibility.Profile S) :
    ∀ (t : GTree S' O' K) (r : Res t), like ag G ε σ τ (carried c g t) (carriedRes c g t r) =
      like ag' C (fun o => ε (g o)) (planOf c σ) (planOf c τ) t r
  | .outcome _, _ => rfl
  | .decision y t, r => by
      by_cases hy : ag' y ∈ C
      · refine ((Relay.like_tree ag G ε σ τ _ _ (c y)).1 fun z hz => (h y z hz).2 hy).trans ?_
        simp only [like]
        rw [ite_eq_left hy]
        exact like_carried h g ε σ τ (t _) (r _)
      · refine ((Relay.like_tree ag G ε σ τ _ _ (c y)).2 fun z hz hG => hy ((h y z hz).1 hG)).trans
          ?_
        simp only [like]
        rw [ite_eq_right hy]
        exact like_carried h g ε σ τ (t _) (r _)
  | .ambiguity _ t, (i, r) => like_carried h g ε σ τ (t i) (r i)
  | .chance ι p t, r => by
      show (ι.elems.map fun i => p i * _).sum = (ι.elems.map fun i => p i * _).sum
      exact congrArg List.sum (List.map_congr_left fun i _ =>
        congrArg (p i * ·) (like_carried h g ε σ τ (t i) (r i)))

end Like

/-! ### Plays -/

/-- **The play of the members** for a play of the player, or for another position of its tree.

* `t`: the second tree (implicit)
* `S`, `S'`, `O`, `O'`, `K`: as in `carried` (implicit)
* `c`, `g`: how the acts are carried out, and the outcomes of the finer model
* `ways`: a way to carry out every act
* the unnamed arguments: the tree of the coarser model (implicit) and a position of it

The result is a position of the tree of the members. -/
def play (c : ∀ y, Relay S (S'.Act y)) (g : O' → O) (ways : ∀ y b, (c y).Way b) :
    {t : GTree S' O' K} → Path t → Path (carried c g t)
  | _, .here => .here
  | .decision y t, .cons (.dec b) q =>
      (ways y b).path (fun b => carried c g (t b)) (play c g ways q)
  | .ambiguity _ _, .cons (.amb i) q => .cons (.amb i) (play c g ways q)
  | .chance _ _ _, .cons (.chn i) q => .cons (.chn i) (play c g ways q)

/-- **The acts of the members on their play**: every act of the player is replaced by the acts that
carry it out.

* `[DecidableEq I]`, `[DecidableEq I']`: equality in `I` can be decided; equality in `I'` can be
  decided
* `ways`: a way to carry out every act
* `t`: the second tree (implicit)
* `q`: a path in the tree
* `h`: `Entity.OwnersFit c ag G ag' C`
* `S`, `S'`, `O`, `O'`, `K`: as in `carried` (implicit)
* `c`: how the acts are carried out (implicit), `h`: the owners fit
* `I`, `ag`, `G`, `I'`, `ag'`, `C`: the players, the owners and the group in the two models
  (implicit)
* `g`: the outcomes of the finer model, `ways`: a way to carry out every act
* the unnamed arguments: the tree of the coarser model (implicit) and a position of it

The result is the equation of the two lists of acts. -/
theorem gHist_play {c : ∀ y, Relay S (S'.Act y)} {ag : Responsibility.OwnerMap S I}
    {G : Responsibility.Group I} {ag' : Responsibility.OwnerMap S' I'}
    {C : Responsibility.Group I'} (h : OwnersFit c ag G ag' C) (g : O' → O)
    (ways : ∀ y b, (c y).Way b) :
    ∀ {t : GTree S' O' K} (q : Path t),
      (play c g ways q).gHist ag G = (q.gHist ag' C).flatMap fun x => (ways x.1 x.2).acts
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision y t, .cons (.dec b) q => by
      let q' : Path (carried c g (t b)) := play c g ways q
      have e : q'.gHist ag G = _ := gHist_play h g ways q
      have k := (ways y b).gHist_path ag G (fun b => carried c g (t b)) q'
      show ((ways y b).path (fun b => carried c g (t b)) q').gHist ag G =
        List.flatMap _ ((if ag' y ∈ C then [(⟨y, b⟩ : Σ y : S'.Y, S'.Act y)] else []) ++
          Path.gHist ag' C q)
      by_cases hy : ag' y ∈ C
      · rw [k.1 fun z hz => (h y z hz).2 hy, e, ite_eq_left hy]
        rfl
      · rw [k.2 fun z hz hG => hy ((h y z hz).1 hG), e, ite_eq_right hy]
        rfl
  | .ambiguity _ _, .cons (.amb _) q => gHist_play h g ways q
  | .chance _ _ _, .cons (.chn _) q => gHist_play h g ways q

end Entity

end SafeAgents
