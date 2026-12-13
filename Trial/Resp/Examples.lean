import Trial.Resp.Embed
import Responsibility.Examples.Fig1
import Responsibility.Examples.Fig1cd
import Responsibility.Examples.Counterexamples
import Responsibility.Examples.Climate

/-!
# Trial: embedded library examples and evaluated degrees (task 2.3)

The specification is `notes/responsibility-bridge.md`, Sections 1.3 and 4.  Trees of the
responsibility library are embedded into event game forms (`Trial/Resp/Embed.lean`) and unfolded
again (`Trial/Resp/Unfold.lean`); the kernel evaluates degrees of `Responsibility/RF.lean` over ℚ
on the round trip and on the original, at all positions (lists along `allPos`).  The toy model's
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
`Profile`; distinct from `SafeAgents.Profile`) -/
abbrev PureProfile (S : Responsibility.Sig) : Type := Responsibility.Profile S

/-- a position of a tree: a path from the root (the library's `Path`) -/
abbrev Position {S : Responsibility.Sig} {O K : Type} (T : Responsibility.GTree S O K) : Type :=
  Responsibility.Path T

/-- a step of a tree from a node to one of its successors (the library's `Step`) -/
abbrev TreeStep {S : Responsibility.Sig} {O K : Type} (t : Responsibility.GTree S O K) : Type :=
  Responsibility.Step t

/-- an undesired outcome set (the library's `Event`) -/
abbrev UndesiredSet (O : Type) : Type := Responsibility.Event O

/-- a resolution of ambiguity per node (the library's `Res`) -/
abbrev ResolutionPerNode {S : Responsibility.Sig} {O K : Type}
    (T : Responsibility.GTree S O K) : Type :=
  Responsibility.Res T

/-! ### The rock-throwing tree (`Responsibility/Examples/Fig1.lean`) -/

namespace Throw

open Responsibility.Examples.Throw

/-- the round trip of the rock-throwing tree -/
abbrev U := roundTrip T ag (wpOutcomeChild T) Profile.first

/-- the owner map of the round trip, into the tree's agents -/
abbrev own := rtOwner T ag (wpOutcomeChild T)

/-- the image is a well-formed event game form (an instance of `embed_wf`) -/
theorem embed_wf : (embed T ag (wpOutcomeChild T)).WF := Resp.embed_wf T ag _ wf

/-- the round trip is well formed (by the kernel) -/
theorem rt_wf : (U).WF := by decide +kernel

/-- the tree has no unary node and no branch of probability zero (by the kernel) -/
theorem noUnary_posProb : T.noUnaryB = true ∧ posB T = true := by decide +kernel

/-- the round trip is a renaming of the tree: the instance of `roundTrip_renaming`, which is
stated and not proved in `Trial/Resp/Embed.lean` -/
theorem rt_renaming :
    Nonempty (Renaming (rtSigHom T ag (wpOutcomeChild T)) (histOutcome T ag) U (T.mapO some)) :=
  roundTrip_renaming T ag _ wf noUnary_posProb.2
    (Responsibility.GTree.noUnary_of_B _ noUnary_posProb.1) _

/-- both trees have 7 positions -/
theorem rt_size : (allPos U).length = 7 ∧ (allPos T).length = 7 := by decide +kernel

/-- variant 3, backward, group {i}: the degrees at all positions agree -/
theorem rt_Rb_odquws_i :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own Gi (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag Gi ε T q := by
  decide +kernel

/-- variant 3, backward, group {i, j}: the degrees at all positions agree -/
theorem rt_Rb_odquws_ij :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own Gij (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag Gij ε T q := by
  decide +kernel

/-- variant 0, backward, group {j}: the degrees at all positions agree -/
theorem rt_Rb_clbodm_j :
    ((allPos U).map fun q => Responsibility.Rb_clbodm own Gj (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_clbodm ag Gj ε T q := by
  decide +kernel

/-- the library's position `v6` is entry 6 of `allPos` -/
theorem allPos_v6 : (allPos T)[6]? = some v6 := by decide +kernel

/-- at the image of `v6`, variant 3 backward for {i, j} is 2, the value of the library's
`Throw.Rb_odquws_v6_ij` -/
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

/-- the round trip -/
abbrev U := roundTrip T ag (wpOutcomeChild T) Profile.first

/-- the owner map of the round trip -/
abbrev own := rtOwner T ag (wpOutcomeChild T)

theorem embed_wf : (embed T ag (wpOutcomeChild T)).WF := Resp.embed_wf T ag _ wf

theorem rt_wf : (U).WF := by decide +kernel

theorem rt_size : (allPos U).length = 7 ∧ (allPos T).length = 7 := by decide +kernel

/-- variant 3, backward: the degrees at all positions agree -/
theorem rt_Rb_odquws :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own G (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε T q := by
  decide +kernel

/-- variant 3, forward: the degrees at all positions agree -/
theorem rt_Rf_odquws :
    ((allPos U).map fun q =>
      Responsibility.Rf_odquws Responsibility.ownerInfo own G (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rf_odquws Responsibility.ownerInfo ag G ε T q := by
  decide +kernel

/-- variant 1, backward: the degrees at all positions agree -/
theorem rt_Rb_lbods :
    ((allPos U).map fun q => Responsibility.Rb_lbods own G (liftEv T ag ε) U q) =
    (allPos T).map fun q => Responsibility.Rb_lbods ag G ε T q := by
  decide +kernel

end Shoot

/-! ### The tree `Climate` (`Responsibility/Examples/Climate.lean`) -/

namespace Climate

open Responsibility.Examples.Climate

/-- the library's tree over ℚ -/
abbrev T0 : Responsibility.GTree Sg (Fin 13) ℚ := T

/-- the round trip -/
abbrev U := roundTrip T0 ag (wpOutcomeChild T0) Profile.first

/-- the owner map of the round trip -/
abbrev own := rtOwner T0 ag (wpOutcomeChild T0)

theorem embed_wf : (embed T0 ag (wpOutcomeChild T0)).WF := Resp.embed_wf T0 ag _ wf

theorem rt_wf : (U).WF := by decide +kernel

theorem rt_size : (allPos U).length = (allPos T0).length := by decide +kernel

/-- variant 3, backward: the degrees at all positions agree -/
theorem rt_Rb_odquws :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own G (liftEv T0 ag ε) U q) =
    (allPos T0).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε T0 q := by
  decide +kernel

/-- variant 2, forward: the degrees at all positions agree -/
theorem rt_Rf_quwods :
    ((allPos U).map fun q =>
      Responsibility.Rf_quwods Responsibility.ownerInfo own G (liftEv T0 ag ε) U q) =
    (allPos T0).map fun q => Responsibility.Rf_quwods Responsibility.ownerInfo ag G ε T0 q := by
  decide +kernel

end Climate

/-! ### The tree `MinProb` (`Responsibility/Examples/Fig1cd.lean`): chance nodes (question D7) -/

namespace MinProb

open Responsibility.Examples.MinProb

/-- the tree with the probabilities 1/4 and 3/4 -/
abbrev T0 : Responsibility.GTree Sg (Fin 6) ℚ := T (1 / 4) (3 / 4)

/-- the round trip -/
abbrev U := roundTrip T0 ag (wpOutcomeChild T0) Profile.first

/-- the owner map of the round trip -/
abbrev own := rtOwner T0 ag (wpOutcomeChild T0)

theorem wf : T0.WF := by decide +kernel

theorem embed_wf : (embed T0 ag (wpOutcomeChild T0)).WF := Resp.embed_wf T0 ag _ wf

theorem rt_wf : (U).WF := by decide +kernel

theorem rt_size : (allPos U).length = (allPos T0).length := by decide +kernel

/-- variant 3, backward: the degrees at all positions agree -/
theorem rt_Rb_odquws :
    ((allPos U).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo own G (liftEv T0 ag ε) U q) =
    (allPos T0).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε T0 q := by
  decide +kernel

/-- the tree with a branch of probability zero -/
abbrev Tz : Responsibility.GTree Sg (Fin 6) ℚ := T 0 1

/-- **a branch of probability zero is dropped**: the round trip of `MinProb.T 0 1` has 3
positions, the tree has 7 -/
theorem rt_size_zero :
    (allPos (roundTrip Tz ag (wpOutcomeChild Tz) Profile.first)).length = 3 ∧
      (allPos Tz).length = 7 := by
  decide +kernel

end MinProb

/-! ### The tree `DmuNeg` (`Responsibility/Examples/Counterexamples.lean`): unary nodes -/

namespace DmuNeg

open Responsibility.Examples.DmuNeg

/-- the round trip -/
abbrev U := roundTrip T ag (wpOutcomeChild T) Profile.first

/-- the owner map of the round trip -/
abbrev own := rtOwner T ag (wpOutcomeChild T)

/-- **unary nodes are contracted**: the round trip of `DmuNeg.T` has 7 positions, the tree
has 11 -/
theorem rt_size : (allPos U).length = 7 ∧ (allPos T).length = 11 := by decide +kernel

/-- variant 3, backward, group {i, j}: at the outcome positions the degrees agree (four
outcomes in both trees) -/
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

/-- the view with both players opened -/
abbrev V := treeView game opened prof .s0

/-- the view with only the human opened; the robot is closed by its policy -/
abbrev VH := treeView game openedH prof .s0

/-- the undesired outcome set: the play ends in `lose` -/
def bad (h : List (Move sig St)) : Prop :=
  EventGameForm.endState (S := sig) St.s0 h = St.lose

instance : DecidablePred bad := fun _ => inferInstanceAs (Decidable (_ = _))

/-- the group of the human -/
def Gh : Finset Mv := {Mv.h}

/-- the group of the robot -/
def Gr : Finset Mv := {Mv.r}

/-- variant 3, forward, at the root, group {h}, both players opened: 1/6 -/
theorem Rf_odquws_h :
    Responsibility.Rf_odquws Responsibility.ownerInfo (treeOwner sig (occLabels game opened .s0))
      Gh bad V .here = (1 / 6 : ℚ) := by
  decide +kernel

/-- variant 3, forward, at the root, group {r}, both players opened: 1/6 -/
theorem Rf_odquws_r :
    Responsibility.Rf_odquws Responsibility.ownerInfo (treeOwner sig (occLabels game opened .s0))
      Gr bad V .here = (1 / 6 : ℚ) := by
  decide +kernel

/-- variant 3, forward, at the root, group {h}, only the human opened: 0.  The degree depends on
the set of opened movers (question C5). -/
theorem Rf_odquws_h_closed :
    Responsibility.Rf_odquws Responsibility.ownerInfo
      (treeOwner sig (occLabels game openedH .s0)) Gh bad VH .here = (0 : ℚ) := by
  decide +kernel

end Toy

end SafeAgents.Resp
