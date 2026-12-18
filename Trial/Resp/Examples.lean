import Trial.Resp.Embed
import Responsibility.Examples.Fig1
import Responsibility.Examples.Fig1cd
import Responsibility.Examples.Counterexamples
import Responsibility.Examples.Climate

/-!
# Trial: library examples embedded and unfolded again; degrees by the kernel (task 2.3)

The specification is `notes/responsibility-bridge.md`, Sections 1.3 and 4.  Each tree of the
library's examples is embedded (`embed`, with the flag of reading (a) of question C33, on which
nothing depends) and unfolded again from the root with every agent opened (`rt`).  The kernel
checks, over ℚ:

* the round trip is well formed, and for trees without branches of probability zero and without
  unary nodes it has as many positions as the tree;
* at every position, in the order of `allPos`, the degrees of responsibility on the round trip
  equal those on the tree: variant 3 of Heitzig and Hiller (`Rb_odquws`, `Rf_odquws`, with the
  group-information model `ownerInfo`) and, as comparisons, variants 0, 1 and 2 (question C4;
  every claim names its measure);
* where the tree has a branch of probability zero or unary nodes (question D7), the round trip is
  smaller;
* on the toy model's view, the degree of variant 3 depends on the opened movers (question C5).

No statement here uses a `sorry`.  The owner map of a round trip is `ag ∘ (rtSigHom …).f`, and
its undesired outcome set is `liftEv`.
-/

namespace SafeAgents.Resp.Examples

open Responsibility (GTree Path OwnerMap)

variable {S : Responsibility.Sig} {O I : Type} [DecidableEq I] [DecidableEq O]

/-- the round trip of a tree over ℚ: embed with the flag of reading (a), unfold from the root
with every agent opened (the profile is not read) -/
abbrev rt (T : GTree S O ℚ) (ag : OwnerMap S I) :=
  treeView (embed T ag (wpOutcomeChild T)) (fun _ => true) Profile.first .here

/-- the owner map of the round trip, into the tree's agents -/
abbrev rtOwn (T : GTree S O ℚ) (ag : OwnerMap S I) :
    OwnerMap (treeSig (embSig T ag) (occLabels (embed T ag (wpOutcomeChild T)) (fun _ => true)
      .here)) I :=
  ag ∘ (rtSigHom T ag (wpOutcomeChild T)).f

/-! ### Rock throwing (`Examples/Fig1.lean`, `Throw`): two agents, decision nodes only -/

namespace Throw

open Responsibility.Examples.Throw

theorem rt_wf : (rt T ag).WF := by decide +kernel

theorem rt_size : (allPos (rt T ag)).length = 7 ∧ (allPos T).length = 7 := by decide +kernel

/-- variant 3, backward, group {i}: equal at all positions -/
theorem rt_Rb_odquws_i : ((allPos (rt T ag)).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo (rtOwn T ag) Gi (liftEv T ag ε)
        (rt T ag) q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag Gi ε T q := by
  decide +kernel

/-- variant 3, backward, group {i, j}: equal at all positions -/
theorem rt_Rb_odquws_ij : ((allPos (rt T ag)).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo (rtOwn T ag) Gij (liftEv T ag ε)
        (rt T ag) q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag Gij ε T q := by
  decide +kernel

/-- variant 0 (strict causation), backward, group {j}: equal at all positions -/
theorem rt_Rb_clbodm_j : ((allPos (rt T ag)).map fun q =>
      Responsibility.Rb_clbodm (rtOwn T ag) Gj (liftEv T ag ε) (rt T ag) q) =
    (allPos T).map fun q => Responsibility.Rb_clbodm ag Gj ε T q := by
  decide +kernel

/-- at the image of the library's position `v6` (the seventh position in the order of
`allPos`), variant 3 backward for {i, j} is 2, the value of `Throw.Rb_odquws_v6_ij` -/
theorem rt_Rb_odquws_v6_ij : (allPos T)[6]? = some v6 ∧
    ((allPos (rt T ag))[6]?).map (fun q => Responsibility.Rb_odquws Responsibility.ownerInfo
      (rtOwn T ag) Gij (liftEv T ag ε) (rt T ag) q) = some 2 := by
  rw [← Responsibility.Examples.Throw.Rb_odquws_v6_ij]
  decide +kernel

end Throw

/-! ### `Shoot` (`Examples/Fig1.lean`): an ambiguity root, one information set across it -/

namespace Shoot

open Responsibility.Examples.Shoot

theorem rt_wf : (rt T ag).WF := by decide +kernel

theorem rt_size : (allPos (rt T ag)).length = 7 ∧ (allPos T).length = 7 := by decide +kernel

theorem rt_Rb_odquws : ((allPos (rt T ag)).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo (rtOwn T ag) G (liftEv T ag ε)
        (rt T ag) q) =
    (allPos T).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε T q := by
  decide +kernel

theorem rt_Rf_odquws : ((allPos (rt T ag)).map fun q =>
      Responsibility.Rf_odquws Responsibility.ownerInfo (rtOwn T ag) G (liftEv T ag ε)
        (rt T ag) q) =
    (allPos T).map fun q => Responsibility.Rf_odquws Responsibility.ownerInfo ag G ε T q := by
  decide +kernel

/-- variant 1, backward -/
theorem rt_Rb_lbods : ((allPos (rt T ag)).map fun q =>
      Responsibility.Rb_lbods (rtOwn T ag) G (liftEv T ag ε) (rt T ag) q) =
    (allPos T).map fun q => Responsibility.Rb_lbods ag G ε T q := by
  decide +kernel

end Shoot

/-! ### `Climate` (`Examples/Climate.lean`) -/

namespace Climate

open Responsibility.Examples.Climate

/-- the tree over ℚ -/
abbrev T₀ : GTree Sg (Fin 13) ℚ := T

theorem rt_wf : (rt T₀ ag).WF := by decide +kernel

theorem rt_size : (allPos (rt T₀ ag)).length = (allPos T₀).length := by decide +kernel

theorem rt_Rb_odquws : ((allPos (rt T₀ ag)).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo (rtOwn T₀ ag) G (liftEv T₀ ag ε)
        (rt T₀ ag) q) =
    (allPos T₀).map fun q => Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε T₀ q := by
  decide +kernel

/-- variant 2, forward -/
theorem rt_Rf_quwods : ((allPos (rt T₀ ag)).map fun q =>
      Responsibility.Rf_quwods Responsibility.ownerInfo (rtOwn T₀ ag) G (liftEv T₀ ag ε)
        (rt T₀ ag) q) =
    (allPos T₀).map fun q => Responsibility.Rf_quwods Responsibility.ownerInfo ag G ε T₀ q := by
  decide +kernel

end Climate

/-! ### `MinProb` (`Examples/Fig1cd.lean`): chance nodes, and a branch of probability zero -/

namespace MinProb

open Responsibility.Examples.MinProb

theorem rt_wf : (rt (T (1/4) (3/4)) ag).WF := by decide +kernel

theorem rt_size : (allPos (rt (T (1/4) (3/4)) ag)).length = (allPos (T (1/4) (3/4))).length := by
  decide +kernel

theorem rt_Rb_odquws : ((allPos (rt (T (1/4) (3/4)) ag)).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo (rtOwn (T (1/4) (3/4)) ag) G
        (liftEv (T (1/4) (3/4)) ag ε) (rt (T (1/4) (3/4)) ag) q) =
    (allPos (T (1/4) (3/4))).map fun q =>
      Responsibility.Rb_odquws Responsibility.ownerInfo ag G ε (T (1/4) (3/4)) q := by
  decide +kernel

/-- with a branch of probability zero the round trip is smaller: 3 positions against 7 (the
branch is dropped and the chance node left with one successor is contracted) -/
theorem rt_size_zero : (allPos (rt (T 0 1) ag)).length = 3 ∧ (allPos (T 0 1)).length = 7 := by
  decide +kernel

end MinProb

/-! ### `DmuNeg` (`Examples/Counterexamples.lean`): unary decision and chance nodes -/

namespace DmuNeg

open Responsibility.Examples.DmuNeg

/-- the unary nodes are contracted: 7 positions against 11 -/
theorem rt_size : (allPos (rt T ag)).length = 7 ∧ (allPos T).length = 11 := by decide +kernel

/-- variant 3, backward, group {i, j}, at the outcomes: 1 at each of the four outcomes in both
trees (the round trip's outcome read at the end of the history), as (IST) for variant 3 predicts
(`odquws_IST`, `Results/Prop2.lean`); at outcome 0 this is `DmuNeg.Rb_odquws_o0` -/
theorem rt_Rb_odquws_outcomes :
    ((allPos (rt T ag)).filterMap fun q => q.outcome?.map fun h =>
      (histOutcome T ag h, Responsibility.Rb_odquws Responsibility.ownerInfo (rtOwn T ag) Gij
        (liftEv T ag ε) (rt T ag) q)) = [(some 0, 1), (some 1, 1), (some 2, 1), (some 3, 1)] ∧
    ((allPos T).filterMap fun q => q.outcome?.map fun o =>
      (o, Responsibility.Rb_odquws Responsibility.ownerInfo ag Gij ε T q)) =
      [(0, 1), (1, 1), (2, 1), (3, 1)] := by
  decide +kernel

end DmuNeg

/-! ### The toy model's view: the degree depends on the opened movers (question C5) -/

namespace Toy

open SafeAgents.Toy SafeAgents.Resp.Toy

/-- the undesired outcome set: the play ends in `lose` -/
def bad (h : List (Move sig St)) : Prop :=
  EventGameForm.endState (S := sig) St.s0 h = St.lose

instance : DecidablePred bad := fun _ => inferInstanceAs (Decidable (_ = _))

/-- the human alone and the robot alone, as groups -/
def Gh : Finset Mv := {Mv.h}
def Gr : Finset Mv := {Mv.r}

/-- variant 3, forward, at the root, both players opened: 1/6 for the human -/
theorem Rf_odquws_h : Responsibility.Rf_odquws Responsibility.ownerInfo
    (treeOwner sig (occLabels game opened .s0)) Gh bad (treeView game opened prof .s0) .here =
      (1/6 : ℚ) := by
  decide +kernel

/-- the same for the robot: 1/6 -/
theorem Rf_odquws_r : Responsibility.Rf_odquws Responsibility.ownerInfo
    (treeOwner sig (occLabels game opened .s0)) Gr bad (treeView game opened prof .s0) .here =
      (1/6 : ℚ) := by
  decide +kernel

/-- only the human opened, the robot closed by its policy: 0 for the human -/
theorem Rf_odquws_h_closed : Responsibility.Rf_odquws Responsibility.ownerInfo
    (treeOwner sig (occLabels game openedH .s0)) Gh bad (treeView game openedH prof .s0) .here =
      (0 : ℚ) := by
  decide +kernel

end Toy

end SafeAgents.Resp.Examples
