import Trial.Resp.EmbedRoundTrip
import Responsibility.Results.IAT

/-!
# Responsibility and the place of an ambiguity: two examples (trial; plan task 4.6)

For a quantity that is linear in the path law, ambiguity about a whole model can be put into one
choice of the ambiguity agent at the start, hidden from the players (`Trial/Ambiguity/Hidden.lean`).
 A measure of responsibility is not of this kind: it compares what a group did with what it could
 have done, at the
positions along the way.  Two pairs of models show what may change.  Every model is the event game
form of a tree of the responsibility library, and the measures are computed on its tree view.

**1. Moving an ambiguity before a choice** (the library's example against its axiom (IAT)).  An
agent chooses between two actions.  After the first one an ambiguity decides between the outcomes 0
and 1; the second one leads to the outcome 2.  Only 0 is undesired.  In `late` the ambiguity comes
after the choice, in `early` before it, hidden from the agent.  At the undesired outcome the
backward responsibility of the agent is

| variant | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| `late` | 0 | 0 | 1 | 1 | 1 |
| `early` | 1 | 1 | 1 | 1 | 1 |

(`late_values`, `early_values`).  That the variants 2 to 4 do not change is a theorem of the library
for all trees, with its group-information model `ownerInfo` (`quwods_IAT`, `odquws_IAT`,
`odquwns_IAT`); the variants 0 and 1 break the axiom (`clbodm_not_IAT`, `lbods_not_IAT`).

**2. An ambiguity that can react to the choice.**  In `react` an ambiguity decides after each of two
actions whether the outcome is undesired, for each action anew.  In `common` one hidden ambiguity at
the start decides for both actions at once.  Variant 3, the risk taken, is 1 after the choice in
`react` and 0 in `common`; the other variants are 0 in both (`react_values`, `common_values`).  So a
hidden choice at the start stands for a reacting ambiguity only if it chooses a whole rule "what
happens after which action", not if it chooses one thing for all actions.

"Variant k" is variant k of Heitzig and Hiller (`Responsibility/RF.lean`); variant 0 is their
benchmark.

**Status**: examples for review; note: `notes/ambiguity.md`.  No `sorry`.
-/

namespace SafeAgents.Ambiguity.ForwardEx

open SafeAgents.Resp Responsibility
open Responsibility.Examples.IATfail hiding ag

/-- The owner of the only decision label: the only agent.

The unnamed argument is the label.  The result is the agent. -/
def ag : Sg.Y → Unit := fun _ => ()

/-- the five backward measures of the only agent at a position of the tree view of a tree, in the
order of the variants 0 to 4.

* `O`: the outcomes
* `[DecidableEq O]`: equality of outcomes is decidable
* `t`: the tree
* `ε`: the undesired outcomes
* `[DecidablePred ε]`: being undesired is decidable

The result lists, for every position of the tree view in the order of the library (each position
before those below it), the five values. -/
def values {O : Type} [DecidableEq O] (t : GTree Sg O ℚ) (ε : O → Prop) [DecidablePred ε] :
    List (List ℚ) :=
  let U := roundTrip t ag (wpOutcomeChild t) Profile.first
  let own := rtOwner t ag (wpOutcomeChild t)
  let bad := liftEv t ag ε
  (allPos U).map fun q => [Rb_clbodm own {()} bad U q, Rb_lbods own {()} bad U q,
    Rb_quwods ownerInfo own {()} bad U q, Rb_odquws ownerInfo own {()} bad U q,
    Rb_odquwns ownerInfo own {()} bad U q]

/-- which positions of the tree view are undesired outcomes.

* `O`: the outcomes
* `[DecidableEq O]`: equality of outcomes is decidable
* `t`: the tree
* `ε`: the undesired outcomes
* `[DecidablePred ε]`: being undesired is decidable

The result is a list of truth values, in the same order as `values`. -/
def undesired {O : Type} [DecidableEq O] (t : GTree Sg O ℚ) (ε : O → Prop) [DecidablePred ε] :
    List Bool :=
  (allPos (roundTrip t ag (wpOutcomeChild t) Profile.first)).map fun q => match q.subtree with
    | .outcome o => decide (liftEv t ag ε o)
    | _ => false

/-! ### Moving an ambiguity before a choice -/

/-- The library's tree in which the ambiguity comes after the choice.  No parameters. -/
abbrev late : GTree Sg (Fin 3) ℚ := T

/-- The library's tree in which the ambiguity comes first, hidden from the agent.  No parameters. -/
abbrev early : GTree Sg (Fin 3) ℚ := T'

/-- both models are well-formed event game forms.  No parameters. -/
theorem late_early_wf : (embed late ag (wpOutcomeChild late)).WF ∧
    (embed early ag (wpOutcomeChild early)).WF :=
  ⟨Resp.embed_wf _ ag _ wf, Resp.embed_wf _ ag _ wf'⟩

/-- **the ambiguity at the start is hidden**: in the event game form of `early` the agent has the
same information state after both resolutions.  No parameters. -/
theorem early_hidden : (embed early ag (wpOutcomeChild early)).info (.player ())
    (.cons (.amb (0 : Fin 2)) .here) = (embed early ag (wpOutcomeChild early)).info (.player ())
      (.cons (.amb (1 : Fin 2)) .here) := rfl

/-- the values in `late`, at the positions: start; after the first action; the outcomes 0, 1 and 2.
The undesired outcome is the third.  No parameters. -/
theorem late_values : undesired late ε = [false, false, true, false, false] ∧
    values late ε = [[0, 0, 0, 0, 0], [0, 0, 1, 1, 1], [0, 0, 1, 1, 1], [0, 0, 1, 1, 1],
      [0, 0, 0, 0, 0]] := by
  decide +kernel

/-- the values in `early`, at the positions: start; after the resolution 0, then after each of the
two actions; after the resolution 1, then after each of the two actions.  The undesired outcome is
the third.  No parameters. -/
theorem early_values : undesired early ε = [false, false, true, false, false, false, false] ∧
    values early ε = [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [1, 1, 1, 1, 1], [0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0], [0, 0, 1, 1, 1], [0, 0, 0, 0, 0]] := by
  decide +kernel

/-! ### An ambiguity that can react to the choice -/

/-- The undesired outcome of the second pair: `true`.

The unnamed argument is the outcome.  The result is a proposition. -/
def und : Bool → Prop := fun o => o = true

/-- being undesired is decidable.  No parameters. -/
instance : DecidablePred und := fun o => inferInstanceAs (Decidable (o = true))

/-- After either action an ambiguity decides whether the outcome is undesired.  No parameters. -/
def react : GTree Sg Bool ℚ :=
  .decision none fun _ => .ambiguity (.fin 1) fun k => .outcome (k == 0)

/-- One ambiguity at the start, hidden from the agent, decides for both actions.  No parameters. -/
def common : GTree Sg Bool ℚ :=
  .ambiguity (.fin 1) fun k => .decision none fun _ => .outcome (k == 0)

/-- both models are well-formed event game forms.  No parameters. -/
theorem react_common_wf : (embed react ag (wpOutcomeChild react)).WF ∧
    (embed common ag (wpOutcomeChild common)).WF :=
  ⟨Resp.embed_wf _ ag _ rfl, Resp.embed_wf _ ag _ rfl⟩

/-- the values in `react`, at the positions: start; after the first action, then its two outcomes;
after the second action, then its two outcomes.  Variant 3 is 1 everywhere after the choice.  No
parameters. -/
theorem react_values : undesired react und = [false, false, true, false, false, true, false] ∧
    values react und = [[0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 1, 0], [0, 0, 0, 1, 0],
      [0, 0, 0, 1, 0], [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]] := by
  decide +kernel

/-- the values in `common`, at the positions: start; after the resolution 0, then after each of the
two actions; after the resolution 1, then after each of the two actions.  All are 0.  No parameters.
-/ theorem common_values : undesired common und = [false, false, true, true, false, false, false] ∧
    values common und = [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]] := by
  decide +kernel

end SafeAgents.Ambiguity.ForwardEx
