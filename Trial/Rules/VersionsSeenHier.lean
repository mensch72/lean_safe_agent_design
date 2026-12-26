import Trial.Rules.VersionsSeenDegree

/-!
# Degrees of responsibility if people see the action, on hierarchies of models

On a hierarchy of models a play is unrolled into a tree (`OpenHier.playTree` in
`SafeAgents/Rules/HierDegree.lean`): the robot decides, then people decide without having seen the
action, then chance draws where the move ends. This file has the tree in which people see the action
before they decide (`OpenHier.seenTree`). It is the same tree with each round split into two
(`Proposal.shown` in `Trial/Rules/VersionsSeen.lean`).

* **`OpenHier.seen_helped_degree`**, **`OpenHier.seen_worst_degree`**: in variant 1 and in variant 2
  the degree of responsibility of the robot for the harm is the sum, over its choices on the way, of
  the same contributions as in the tree in which people do not see the action
  (`OpenHier.helped_degree`, `OpenHier.worst_degree`).
* **`OpenHier.seen_risk_degree`**: in variant 3, the risk taken, it is at least the sum of the risks
  that the actions have in the other tree (`OpenHier.risk_degree`). It can be greater
  (`Trial/Rules/VersionsSeenExample.lean`).
-/

namespace SafeAgents.OpenHier

open Hierarchy Constrained
open Responsibility (Path OwnerMap InfoModel Rb_lbods Rb_quwods Rb_odquws)

variable {H A Ar C ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St} {R : Reactions ι St Ar C}
  {F : Finset (Sit ι St)} {harmful : Sit ι St → Bool} [DecidableEq (Sit ι St)] [DecidableEq Ar]
  [Fintype Ar]

variable (N R F harmful) in
/-- **The tree of a play in which people see the robot's action before they decide.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq Ar]`, `[Fintype Ar]`: situations and actions can be told
  apart, and there are finitely many actions
* `N`: the hierarchy of models
* `R`: what the humans may do
* `F`: a finite set of situations that a play does not leave
* `harmful`: the harmful situations at the edge
* `n`: a bound of the number of rounds; each round of the play has two here
* `x`: the situation at the start

The result is a tree whose ends carry the situation reached. -/
noncomputable def seenTree (n : ℕ) (x : {s // s ∈ F}) :=
  (N.rounds R F harmful).shown.peopleTree (Proposal.seen fun x => N.roundMay R.may x.1) n (.inl x)

variable (N R F harmful) in
/-- **The robot's choices on the way to a node of the tree in which people see the action.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq Ar]`, `[Fintype Ar]`: as in `seenTree`
* `N`: the hierarchy of models
* `R`: what the humans may do
* `F`: a finite set of situations that a play does not leave
* `harmful`: the harmful situations at the edge
* `n`, `x`: a bound of the number of rounds, and the start (implicit)
* `p`: the node

The result is a list: the situation and the action, one entry for each choice. A hand-over gives no
entry, and neither does a step in which the robot waits for the people. -/
noncomputable def seenChoicesTo {n : ℕ} {x : {s // s ∈ F}}
    (p : Path (N.seenTree R F harmful n x)) : List (Sit ι St × Ar) :=
  ((N.rounds R F harmful).seenMoves (fun x => N.roundMay R.may x.1) p).filterMap fun c =>
    c.2.map fun a => (c.1.1, a)

variable {I : Type} [DecidableEq I]
  {ag : OwnerMap ((N.rounds R F harmful).shown.peopleSig
    (Proposal.seen fun x => N.roundMay R.may x.1)) I} {G : Responsibility.Group I}
  {IM : InfoModel I ((N.rounds R F harmful).shown.peopleSig
    (Proposal.seen fun x => N.roundMay R.may x.1)) ({s // s ∈ F} ⊕ {s // s ∈ F} × Option Ar) ℝ}
  (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F) (hG : ∀ y, ag (.inl y) ∈ G)
  (hP : ∀ y, ag (.inr y) ∉ G) {n : ℕ} {x : {s // s ∈ F}} (hn : 2 * N.base.rank x.1 + 1 ≤ n)
  (p : Path (N.seenTree R F harmful n x))

include hN hS hR hF hn in
omit [DecidableEq I] in
/-- The sum over the choices in rounds, by the contributions on the hierarchy.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq Ar]`, `[Fintype Ar]`: as in `seenTree`
* `N`, `R`, `F`, `harmful`: the hierarchy, what the humans may do, a finite set of situations that a
  play does not leave, and the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `n`, `x`, `hn`: the start, and a bound of twice its rank (the first two implicit)
* `p`: a node of the tree
* `f`, `g`, `h`: a number for each choice in rounds and on the hierarchy; they agree (the first two
  implicit)

The result is an equation. -/
theorem sum_seenChoices {f : {s // s ∈ F} → Option Ar → ℝ} {g : Sit ι St → Ar → ℝ}
    (h : ∀ y, (N.rounds R F harmful).model.terminal y = false →
      ∀ o ∈ N.roundMenu y.1, f y o = (o.map (g y.1)).getD 0) :
    (((N.rounds R F harmful).seenMoves (fun x => N.roundMay R.may x.1) p).map
      fun c => f c.1 c.2).sum =
        ((N.seenChoicesTo R F harmful p).map fun c => g c.1 c.2).sum := by
  have hD := rounds_ok (harmful := harmful) hN hS hR hF
  have hC : (N.rounds R F harmful).May fun x => N.roundMay R.may x.1 :=
    may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩
  refine (congrArg List.sum (List.map_congr_left fun c hc => ?_)).trans (sum_actions g _)
  have h1 := Proposal.seenMoves_ok hD hC
    (Proposal.ofPeople_tree (s := .inl x) (Proposal.shown_ok hD) hn) p hc
  exact h c.1 h1.1 c.2 h1.2

include hN hS hR hF hG hP hn

/-- **Variant 1, guaranteed likelihood, if people see the action**: at every node of the tree the
degree of responsibility of the robot for the harm is the sum of the contributions by what nobody
can undo, the same ones as in the tree in which people do not see the action.

* `H`, `A`, `Ar`, `C`, `ι`, `St`, `I`: the players, the players' actions, the robot's actions, what
  the humans can do in one move, the names of the models, the states of each model, the players of
  the tree (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq Ar]`, `[Fintype Ar]`, `[DecidableEq I]`: as in
  `seenTree`; the players of the tree can be told apart
* `N`, `R`, `F`, `harmful`: the hierarchy, what the humans may do, a finite set of situations that a
  play does not leave, and the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans (the first two implicit)
* `n`, `x`, `hn`: the start, and a bound of twice its rank (the first two implicit)
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem seen_helped_degree :
    Rb_lbods ag G (N.rounds R F harmful).shown.harmEvent (N.seenTree R F harmful n x) p =
      ((N.seenChoicesTo R F harmful p).map fun c => N.helpRise R (atHarm harmful) c.1 c.2).sum :=
  (Proposal.seen_helped_degree (rounds_ok hN hS hR hF)
    (may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) hG hP hn
      (fun _ => FinDist.pure none) p).trans
    (sum_seenChoices hN hS hR hF hn p fun _ hy _ ho => helpRise_rounds hN hS hR hF _ hy ho)

/-- **Variant 2, minimax likelihood, if people see the action**: at every node of the tree the
degree of responsibility of the robot for the harm is the sum of the contributions by what the robot
can still promise, the same ones as in the tree in which people do not see the action.

* `H`, `A`, `Ar`, `C`, `ι`, `St`, `I`: the players, the players' actions, the robot's actions, what
  the humans can do in one move, the names of the models, the states of each model, the players of
  the tree (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq Ar]`, `[Fintype Ar]`, `[DecidableEq I]`: as in
  `seenTree`; the players of the tree can be told apart
* `N`, `R`, `F`, `harmful`: the hierarchy, what the humans may do, a finite set of situations that a
  play does not leave, and the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans (the first two implicit)
* `n`, `x`, `hn`: the start, and a bound of twice its rank (the first two implicit)
* `p`: a node of the tree, for example an end of the play
* `IM`, `hIM`: an information model that keeps the labels apart (the first implicit)

The result is an equation. -/
theorem seen_worst_degree (hIM : KeepsLabels IM) :
    Rb_quwods IM ag G (N.rounds R F harmful).shown.harmEvent (N.seenTree R F harmful n x) p =
      ((N.seenChoicesTo R F harmful p).map fun c => N.worstRise R (atHarm harmful) c.1 c.2).sum :=
  (Proposal.seen_worst_degree (rounds_ok hN hS hR hF)
    (may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) hG hP hn
      (fun _ => FinDist.pure none) p hIM).trans
    (sum_seenChoices hN hS hR hF hn p fun _ hy _ ho => worstRise_rounds hN hS hR hF _
      (fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) (fun _ _ => rfl) hy ho)

/-- **Variant 3, risk taken, if people see the action**: at every node of the tree the degree of
responsibility of the robot for the harm is at least the sum of the risks that its choices have in
the tree in which people do not see the action.

* `H`, `A`, `Ar`, `C`, `ι`, `St`, `I`: the players, the players' actions, the robot's actions, what
  the humans can do in one move, the names of the models, the states of each model, the players of
  the tree (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq Ar]`, `[Fintype Ar]`, `[DecidableEq I]`: as in
  `seenTree`; the players of the tree can be told apart
* `N`, `R`, `F`, `harmful`: the hierarchy, what the humans may do, a finite set of situations that a
  play does not leave, and the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans (the first two implicit)
* `n`, `x`, `hn`: the start, and a bound of twice its rank (the first two implicit)
* `p`: a node of the tree, for example an end of the play
* `IM`, `hIM`: an information model that keeps the labels apart (the first implicit)

The result is an inequality. -/
theorem seen_risk_degree (hIM : KeepsLabels IM) :
    ((N.seenChoicesTo R F harmful p).map fun c => N.riskRise R (atHarm harmful) c.1 c.2).sum ≤
      Rb_odquws IM ag G (N.rounds R F harmful).shown.harmEvent (N.seenTree R F harmful n x) p :=
  (sum_seenChoices hN hS hR hF hn p fun _ hy _ ho =>
    riskRise_rounds hN hS hR hF (fun _ => FinDist.pure none) hy ho).symm.trans_le
    (Proposal.seen_risk_degree (rounds_ok hN hS hR hF)
      (may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) hG hP hn
        (fun _ => FinDist.pure none) p hIM)

end SafeAgents.OpenHier
