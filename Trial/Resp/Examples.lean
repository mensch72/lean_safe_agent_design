import Trial.Resp.EmbedRoundTrip
import Trial.Resp.UnfoldToy
import Responsibility.Examples.Fig1
import Responsibility.Examples.Fig1cd
import Responsibility.Examples.Counterexamples
import Responsibility.Examples.Climate

/-!
# Embedded library examples and evaluated degrees (task 2.3)

The specification is `notes/responsibility-bridge.md`, Sections 1.3 and 4.  Trees of the
responsibility library are embedded into event game forms (`Trial/Resp/Embed.lean`) and unfolded
again (`SafeAgents/Resp/Unfold.lean`); the kernel evaluates degrees of `Responsibility/RF.lean` over
ℚ on the round trip and on the original, at all positions (lists along `allPos`).  The toy model's
view is evaluated in the same way (L13, L15).

Every claim names its measure: "variant k" is variant k of Heitzig and Hiller (`RF.lean`);
variant 3 is taken with the library's group-information model `ownerInfo`.  The waypoint flag of
the embeddings is `wpOutcomeChild` (reading (a) of question C33); no value depends on it
(`unfold_embed_wp`).  The profile of the round trips is `Profile.first`; it is never read,
because every agent is opened.
-/

namespace SafeAgents.Resp

/-! ### Aliases (specification, Section 4.3) -/

/-- a pure profile of a tree signature: one action for every information set (the library's
`Profile`; distinct from `SafeAgents.Profile`).
Mathematically a pure strategy profile `σ`, one action `σ(y)` for every information-set label `y` of
the signature.

* `S`: the tree signature of the library: its information-set labels and their actions

The result is the type of such profiles, `Responsibility.Profile S`. -/
abbrev PureProfile (S : Responsibility.Sig) : Type := Responsibility.Profile S

/-- a position of a tree: a path from the root (the library's `Path`).
A position `q` is named by the sequence of steps that leads from the root of `T` to it.

* `S`: the tree signature of `T`
* `O`: the outcomes of `T`
* `K`: the scalars, the type of the chance probabilities of `T`
* `T`: the tree whose positions are meant

The result is the type `Responsibility.Path T` of the positions of `T`. -/
abbrev Position {S : Responsibility.Sig} {O K : Type} (T : Responsibility.GTree S O K) : Type :=
  Responsibility.Path T

/-- a step of a tree from a node to one of its successors (the library's `Step`).

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars of `t`
* `t`: the node whose steps are meant (a tree, read at its root)

The result is the type `Responsibility.Step t` of the steps from the root of `t` to one of its
successors. -/
abbrev TreeStep {S : Responsibility.Sig} {O K : Type} (t : Responsibility.GTree S O K) : Type :=
  Responsibility.Step t

/-- an undesired outcome set (the library's `Event`).
Mathematically a set `ε ⊆ O` of outcomes, as a predicate.

* `O`: the outcomes

The result is the type `Responsibility.Event O` of such sets. -/
abbrev UndesiredSet (O : Type) : Type := Responsibility.Event O

/-- a resolution of ambiguity per node (the library's `Res`).

* `S`, `O`, `K`: the tree signature, the outcomes and the scalars of `T`
* `T`: the tree whose ambiguity nodes are resolved

The result is the type `Responsibility.Res T`. -/
abbrev ResolutionPerNode {S : Responsibility.Sig} {O K : Type}
    (T : Responsibility.GTree S O K) : Type :=
  Responsibility.Res T

/-! ### The rock-throwing tree (`Responsibility/Examples/Fig1.lean`) -/

namespace Throw

open Responsibility.Examples.Throw

/-- the round trip of the rock-throwing tree.
It is `roundTrip T ag (wpOutcomeChild T) Profile.first` for the library's rock-throwing tree `T`
and owner map `ag`, with the waypoint flag of reading (a) and the first action as the profile
(never read).  It has no parameters; the result is a tree of the library whose outcomes are
`Option O`. -/
abbrev U := roundTrip T ag (wpOutcomeChild T) Profile.first

/-- the owner map of the round trip, into the tree's agents.
It is `rtOwner T ag (wpOutcomeChild T)`.  It has no parameters; the result is an owner map from
the labels of the round trip `U` to the agents of the tree. -/
abbrev own := rtOwner T ag (wpOutcomeChild T)

/-- the image is a well-formed event game form (an instance of `embed_wf`).
It states `(embed T ag (wpOutcomeChild T)).WF` for the library's tree `T` and owner map `ag`,
from the library's proof `wf` that `T` is well formed.  It has no parameters. -/
theorem embed_wf : (embed T ag (wpOutcomeChild T)).WF := Resp.embed_wf T ag _ wf

/-- the round trip is well formed (by the kernel).
It states `U.WF`, by kernel evaluation.  It has no parameters. -/
theorem rt_wf : (U).WF := by decide +kernel

/-- the tree has no unary node and no branch of probability zero (by the kernel).
It states `T.noUnaryB = true ∧ posB T = true`, the two hypotheses of `roundTrip_renaming`.  It
has no parameters. -/
theorem noUnary_posProb : T.noUnaryB = true ∧ posB T = true := by decide +kernel

/-- the round trip is a renaming of the tree: the instance of `roundTrip_renaming`, which is
proved in `Trial/Resp/EmbedRoundTrip.lean`.
It states that a `Renaming (rtSigHom …) (histOutcome T ag) U (T.mapO some)` exists: the round
trip `U` is the tree `T` with its outcomes `o` read as `some o`, its labels and actions renamed,
and its successors re-indexed.  It has no parameters. -/
theorem rt_renaming :
    Nonempty (Renaming (rtSigHom T ag (wpOutcomeChild T)) (histOutcome T ag) U (T.mapO some)) :=
  roundTrip_renaming T ag _ wf noUnary_posProb.2
    (Responsibility.GTree.noUnary_of_B _ noUnary_posProb.1) _

/-- both trees have 7 positions.
It states that `allPos` lists 7 positions of the round trip `U` and 7 of the tree `T`, by kernel
evaluation.  It has no parameters. -/
theorem rt_size : (allPos U).length = 7 ∧ (allPos T).length = 7 := by decide +kernel

/-- variant 3, backward, group {i}: the degrees at all positions agree.
It states that the list of the degrees `Rb_odquws ownerInfo own Gi (liftEv T ag ε) U q` over the
positions `q` of the round trip `U` (in the order of `allPos`) equals the list of the degrees
`Rb_odquws ownerInfo ag Gi ε T q` over the positions of `T`, for the library's undesired set `ε`
and group `Gi`, by kernel evaluation.  It has no parameters. -/
theorem rt_Rb_odquws_i :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own Gi (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag Gi ε T q := by
  decide +kernel

/-- variant 3, backward, group {i, j}: the degrees at all positions agree.
As `rt_Rb_odquws_i`, for the group `Gij`.  It has no parameters. -/
theorem rt_Rb_odquws_ij :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own Gij (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag Gij ε T q := by
  decide +kernel

/-- variant 0, backward, group {j}: the degrees at all positions agree.
As `rt_Rb_odquws_i`, for variant 0 (`Rb_clbodm`, without information model) and the group `Gj`.
It has no parameters. -/
theorem rt_Rb_clbodm_j :
    ((allPos U).map fun q => Responsibility.Rb_clbodm own Gj (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_clbodm ag Gj ε T q := by
  decide +kernel

/-- the library's position `v6` is entry 6 of `allPos`.
It states `(allPos T)[6]? = some v6`, by kernel evaluation; so entry 6 of the round trip's list
is the image of `v6`.  It has no parameters. -/
theorem allPos_v6 : (allPos T)[6]? = some v6 := by decide +kernel

/-- at the image of `v6`, variant 3 backward for {i, j} is 2, the value of the library's
`Throw.Rb_odquws_v6_ij`.
It states that the degree `Rb_odquws ownerInfo own Gij (liftEv T ag ε) U` at entry 6 of
`allPos U` is `some 2`, by kernel evaluation.  It has no parameters. -/
theorem rt_Rb_odquws_v6_ij :
    ((allPos U)[6]?.map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own Gij (liftEv T ag ε) U q) =
    some 2 := by
  decide +kernel

end Throw

/-! ### The tree `Shoot` (`Fig1.lean`): an ambiguity root, one information set across its
branches (question B6) -/

namespace Shoot

open Responsibility.Examples.Shoot

/-- the round trip.
It is `roundTrip T ag (wpOutcomeChild T) Profile.first` for the library's tree `Shoot.T` and its
owner map `ag`.  It has no parameters; the result is a tree of the library with outcomes
`Option O`. -/
abbrev U := roundTrip T ag (wpOutcomeChild T) Profile.first

/-- the owner map of the round trip.
It is `rtOwner T ag (wpOutcomeChild T)`.  It has no parameters; the result is an owner map from
the labels of `U` to the agents of the tree. -/
abbrev own := rtOwner T ag (wpOutcomeChild T)

/-- the image of the tree `Shoot.T` is a well-formed event game form (an instance of `embed_wf`).
It has no parameters. -/
theorem embed_wf : (embed T ag (wpOutcomeChild T)).WF := Resp.embed_wf T ag _ wf

/-- the round trip `U` is a well-formed tree, by kernel evaluation.  It has no parameters. -/
theorem rt_wf : (U).WF := by decide +kernel

/-- both trees have 7 positions: `allPos` lists 7 positions of `U` and 7 of `T`, by kernel
evaluation.  It has no parameters. -/
theorem rt_size : (allPos U).length = 7 ∧ (allPos T).length = 7 := by decide +kernel

/-- variant 3, backward: the degrees at all positions agree.
It states that the list of the degrees `Rb_odquws ownerInfo own G (liftEv T ag ε) U q` over the
positions `q` of `U` equals that of `Rb_odquws ownerInfo ag G ε T q` over the positions of `T`,
for the library's group `G` and undesired set `ε`, by kernel evaluation.  It has no parameters. -/
theorem rt_Rb_odquws :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own G (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε T q := by
  decide +kernel

/-- variant 3, forward: the degrees at all positions agree.
As `rt_Rb_odquws`, for the forward degree `Rf_odquws`.  It has no parameters. -/
theorem rt_Rf_odquws :
    ((allPos U).map fun q =>
      Responsibility.Rf_odquws Responsibility.ownerInfo own G (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rf_odquws Responsibility.ownerInfo ag G ε T q := by
  decide +kernel

/-- variant 1, backward: the degrees at all positions agree.
As `rt_Rb_odquws`, for variant 1 backward (`Rb_lbods`, without information model).  It has no
parameters. -/
theorem rt_Rb_lbods :
    ((allPos U).map fun q => Responsibility.Rb_lbods own G (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_lbods ag G ε T q := by
  decide +kernel

end Shoot

/-! ### The tree `Climate` (`Responsibility/Examples/Climate.lean`) -/

namespace Climate

open Responsibility.Examples.Climate

/-- the library's tree over ℚ.
It has no parameters; the result is the library's `Climate.T`, of type `GTree Sg (Fin 13) ℚ`. -/
abbrev T0 : Responsibility.GTree Sg (Fin 13) ℚ := T

/-- the round trip.
It is `roundTrip T0 ag (wpOutcomeChild T0) Profile.first`.  It has no parameters. -/
abbrev U := roundTrip T0 ag (wpOutcomeChild T0) Profile.first

/-- the owner map of the round trip.
It is `rtOwner T0 ag (wpOutcomeChild T0)`.  It has no parameters. -/
abbrev own := rtOwner T0 ag (wpOutcomeChild T0)

/-- the image of the tree `T0` is a well-formed event game form (an instance of `embed_wf`).  It
has no parameters. -/
theorem embed_wf : (embed T0 ag (wpOutcomeChild T0)).WF := Resp.embed_wf T0 ag _ wf

/-- the round trip `U` is a well-formed tree, by kernel evaluation.  It has no parameters. -/
theorem rt_wf : (U).WF := by decide +kernel

/-- the round trip `U` and the tree `T0` have equally many positions (`allPos`), by kernel
evaluation.  It has no parameters. -/
theorem rt_size : (allPos U).length = (allPos T0).length := by decide +kernel

/-- variant 3, backward: the degrees at all positions agree.
It states the equality of the lists of the degrees `Rb_odquws ownerInfo · G ·` over the positions
of `U` (with `own` and `liftEv T0 ag ε`) and of `T0` (with `ag` and `ε`), by kernel evaluation.
It has no parameters. -/
theorem rt_Rb_odquws :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own G (liftEv T0 ag ε) U q) =
    (allPos T0).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε T0 q := by
  decide +kernel

/-- variant 2, forward: the degrees at all positions agree.
As `rt_Rb_odquws`, for the forward degree `Rf_quwods`.  It has no parameters. -/
theorem rt_Rf_quwods :
    ((allPos U).map fun q =>
      Responsibility.Rf_quwods Responsibility.ownerInfo own G (liftEv T0 ag ε) U q) =
    (allPos T0).map fun q => Responsibility.Rf_quwods Responsibility.ownerInfo ag G ε T0 q := by
  decide +kernel

end Climate

/-! ### The tree `MinProb` (`Responsibility/Examples/Fig1cd.lean`): chance nodes (question D7) -/

namespace MinProb

open Responsibility.Examples.MinProb

/-- the tree with the probabilities 1/4 and 3/4.
It has no parameters; the result is `MinProb.T (1 / 4) (3 / 4)`, of type `GTree Sg (Fin 6) ℚ`. -/
abbrev T0 : Responsibility.GTree Sg (Fin 6) ℚ := T (1 / 4) (3 / 4)

/-- the round trip.
It is `roundTrip T0 ag (wpOutcomeChild T0) Profile.first`.  It has no parameters. -/
abbrev U := roundTrip T0 ag (wpOutcomeChild T0) Profile.first

/-- the owner map of the round trip.
It is `rtOwner T0 ag (wpOutcomeChild T0)`.  It has no parameters. -/
abbrev own := rtOwner T0 ag (wpOutcomeChild T0)

/-- the tree `T0` is well formed (`T0.WF`), by kernel evaluation.  It has no parameters. -/
theorem wf : T0.WF := by decide +kernel

/-- the image of the tree `T0` is a well-formed event game form (an instance of `embed_wf`).  It
has no parameters. -/
theorem embed_wf : (embed T0 ag (wpOutcomeChild T0)).WF := Resp.embed_wf T0 ag _ wf

/-- the round trip `U` is a well-formed tree, by kernel evaluation.  It has no parameters. -/
theorem rt_wf : (U).WF := by decide +kernel

/-- the round trip `U` and the tree `T0` have equally many positions (`allPos`), by kernel
evaluation.  It has no parameters. -/
theorem rt_size : (allPos U).length = (allPos T0).length := by decide +kernel

/-- variant 3, backward: the degrees at all positions agree.
It states the equality of the lists of the degrees `Rb_odquws ownerInfo · G ·` over the positions
of `U` (with `own` and `liftEv T0 ag ε`) and of `T0` (with `ag` and `ε`), by kernel evaluation.
It has no parameters. -/
theorem rt_Rb_odquws :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own G (liftEv T0 ag ε) U q) =
    (allPos T0).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε T0 q := by
  decide +kernel

/-- the tree with a branch of probability zero.
It has no parameters; the result is `MinProb.T 0 1`, of type `GTree Sg (Fin 6) ℚ`. -/
abbrev Tz : Responsibility.GTree Sg (Fin 6) ℚ := T 0 1

/-- **a branch of probability zero is dropped**: the round trip of `MinProb.T 0 1` has 3
positions, the tree has 7.
The statement is evaluated by the kernel.  It has no parameters. -/
theorem rt_size_zero :
    (allPos (roundTrip Tz ag (wpOutcomeChild Tz) Profile.first)).length = 3 ∧
      (allPos Tz).length = 7 := by
  decide +kernel

end MinProb

/-! ### The tree `DmuNeg` (`Responsibility/Examples/Counterexamples.lean`): unary nodes -/

namespace DmuNeg

open Responsibility.Examples.DmuNeg

/-- the round trip.
It is `roundTrip T ag (wpOutcomeChild T) Profile.first` for the library's tree `DmuNeg.T`.  It
has no parameters. -/
abbrev U := roundTrip T ag (wpOutcomeChild T) Profile.first

/-- the owner map of the round trip.
It is `rtOwner T ag (wpOutcomeChild T)`.  It has no parameters. -/
abbrev own := rtOwner T ag (wpOutcomeChild T)

/-- **unary nodes are contracted**: the round trip of `DmuNeg.T` has 7 positions, the tree
has 11.
The statement is evaluated by the kernel.  It has no parameters. -/
theorem rt_size : (allPos U).length = 7 ∧ (allPos T).length = 11 := by decide +kernel

/-- variant 3, backward, group {i, j}: at the outcome positions the degrees agree (four
outcomes in both trees).
It states the equality of the lists of the degrees `Rb_odquws ownerInfo · Gij ·` over the
positions `q` with `q.outcome?.isSome` of `U` (with `own` and `liftEv T ag ε`) and of `T` (with
`ag` and `ε`), by kernel evaluation.  It has no parameters. -/
theorem rt_Rb_odquws_outcomes :
    (((allPos U).filter fun q => q.outcome?.isSome).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own Gij (liftEv T ag ε) U q) =
    ((allPos T).filter fun q => q.outcome?.isSome).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo ag Gij ε T q := by
  decide +kernel

end DmuNeg

/-! ### The toy model's view (L13, L15; question C5) -/

namespace Toy

open SafeAgents.Toy

/-- the view with both players opened.
It is `treeView game opened prof .s0`: the toy model `game` unfolded from the state `s0`, the
movers `opened` choosing in the tree, the others following the profile `prof`.  It has no
parameters; the result is a tree of the library. -/
abbrev V := treeView game opened prof .s0

/-- the view with only the human opened; the robot is closed by its policy.
It is `treeView game openedH prof .s0`.  It has no parameters. -/
abbrev VH := treeView game openedH prof .s0

/-- the undesired outcome set: the play ends in `lose`.
Mathematically the set of the histories `h` with `end(s0, h) = lose`.

* `h`: the history of the toy model, a list of moves from `s0`

The result is the proposition that the end state of `h` from `s0` is `lose`. -/
def bad (h : List (Move sig St)) : Prop :=
  EventGameForm.endState (S := sig) St.s0 h = St.lose

/-- the decision of `bad`: an equality of states, decided.  It has no parameters. -/
instance : DecidablePred bad := fun _ => inferInstanceAs (Decidable (_ = _))

/-- the group of the human.
The singleton `{h}` of movers.  It has no parameters. -/
def Gh : Finset Mv := {Mv.h}

/-- the group of the robot.
The singleton `{r}` of movers.  It has no parameters. -/
def Gr : Finset Mv := {Mv.r}

/-- variant 3, forward, at the root, group {h}, both players opened: 1/6.
It states that `Rf_odquws ownerInfo (treeOwner sig (occLabels game opened .s0)) Gh bad V .here`
is `1/6` in ℚ, by kernel evaluation.  It has no parameters. -/
theorem Rf_odquws_h :
    Responsibility.Rf_odquws Responsibility.ownerInfo (treeOwner sig (occLabels game opened .s0))
      Gh bad V .here = (1 / 6 : ℚ) := by
  decide +kernel

/-- variant 3, forward, at the root, group {r}, both players opened: 1/6.
As `Rf_odquws_h`, for the group `Gr`.  It has no parameters. -/
theorem Rf_odquws_r :
    Responsibility.Rf_odquws Responsibility.ownerInfo (treeOwner sig (occLabels game opened .s0))
      Gr bad V .here = (1 / 6 : ℚ) := by
  decide +kernel

/-- variant 3, forward, at the root, group {h}, only the human opened: 0.  The degree depends on
the set of opened movers (question C5).
It states that the degree of `Rf_odquws_h`, with `openedH` and the view `VH`, is `0` in ℚ, by
kernel evaluation.  It has no parameters. -/
theorem Rf_odquws_h_closed :
    Responsibility.Rf_odquws Responsibility.ownerInfo
      (treeOwner sig (occLabels game openedH .s0)) Gh bad VH .here = (0 : ℚ) := by
  decide +kernel

end Toy

end SafeAgents.Resp
