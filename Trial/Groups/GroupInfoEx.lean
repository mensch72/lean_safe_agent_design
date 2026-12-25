import Trial.Resp.EmbedRoundTrip
import Responsibility.Examples.Climate

/-!
# Groups of agents: what a group cannot tell apart, an example (trial; plan task 4.7)

The backward responsibility of a group compares what the group did with what it could have done as
far as it could tell.  Which positions of the tree a group cannot tell apart is a parameter of the
measure, the **group-information model** of the responsibility library:

* `ownerInfo` (the default, the model of the responsibility paper): the positions with the label of
  the member who moves, so the information set of this member;
* `groupRecall`: of these, only the positions with the same earlier actions of the group's members.

The tree stores the information of the member who moves and of nobody else, so which of the two is
meant is for the user of the measure to say (decision 9 of the plan, as amended).  The
example shows that the parameter matters.  The model is the event game form of the library's tree
`ClimateAgent.T`: first agent `j` chooses the state of the climate, then agent `i`, who does not see
`j`'s choice, acts; two of the four outcomes are undesired.

* `Rb_quwods_ownerInfo`, `Rb_odquwns_ownerInfo`: with `ownerInfo` the group `{i, j}` has the
  backward responsibility 0 at every position, for the variants 2 and 4;
* `Rb_quwods_groupRecall`, `Rb_odquwns_groupRecall`: with `groupRecall` it has the backward
  responsibility 1 at the two undesired outcomes and 0 elsewhere.

**Status**: for review.  No `sorry`.
-/

namespace SafeAgents.Groups.GroupInfoEx

open SafeAgents.Resp Responsibility.Examples.ClimateAgent

/-- the event game form of the tree: one move for each decision, in the order of the tree, with the
waypoints at the outcomes.  It has no parameters. -/
abbrev game := embed (T (K := ℚ)) ag (wpOutcomeChild T)

/-- the tree view of `game`, with every agent opened.  It has no parameters. -/
abbrev U := roundTrip (T (K := ℚ)) ag (wpOutcomeChild T) Profile.first

/-- the owner map of the tree view: which agent moves at which label.  It has no parameters. -/
abbrev own := rtOwner (T (K := ℚ)) ag (wpOutcomeChild T)

/-- the undesired outcomes, read on the tree view.  It has no parameters. -/
abbrev bad := liftEv (T (K := ℚ)) ag ε

/-- the model is well formed.  It has no parameters. -/
theorem game_wf : game.WF := Resp.embed_wf _ ag _ wf

/-- the list of the positions of the tree view: the start, `i`'s two decision nodes, each followed
by its two outcomes.  The theorem states for each position whether it is an undesired outcome.  It
has no parameters. -/
theorem bad_positions :
    ((allPos U).map fun q => match q.subtree with
      | .outcome o => decide (bad o)
      | _ => false) = [false, false, false, true, false, true, false] := by
  decide +kernel

/-- **variant 2, the member's information set**: the group `{i, j}` has the backward responsibility
0 at every position.  It has no parameters. -/
theorem Rb_quwods_ownerInfo :
    ((allPos U).map fun q => Responsibility.Rb_quwods Responsibility.ownerInfo own Gij bad U q)
      = [0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- **variant 2, group recall**: the group `{i, j}` has the backward responsibility 1 at the two
undesired outcomes and 0 elsewhere.  It has no parameters. -/
theorem Rb_quwods_groupRecall :
    ((allPos U).map fun q => Responsibility.Rb_quwods Responsibility.groupRecall own Gij bad U q)
      = [0, 0, 0, 1, 0, 1, 0] := by
  decide +kernel

/-- **variant 4, the member's information set**: the group `{i, j}` has the backward responsibility
0 at every position.  It has no parameters. -/
theorem Rb_odquwns_ownerInfo :
    ((allPos U).map fun q => Responsibility.Rb_odquwns Responsibility.ownerInfo own Gij bad U q)
      = [0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- **variant 4, group recall**: the group `{i, j}` has the backward responsibility 1 at the two
undesired outcomes and 0 elsewhere.  It has no parameters. -/
theorem Rb_odquwns_groupRecall :
    ((allPos U).map fun q => Responsibility.Rb_odquwns Responsibility.groupRecall own Gij bad U q)
      = [0, 0, 0, 1, 0, 1, 0] := by
  decide +kernel

end SafeAgents.Groups.GroupInfoEx
