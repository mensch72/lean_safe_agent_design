import SafeAgents.Examples.Toy
import SafeAgents.Resp.Unfold

/-!
# The toy model unfolded into a tree of the responsibility library, by the kernel

`SafeAgents/Examples/Toy.lean` has a small model with a human, a robot and chance.  Here it is
unfolded with `treeView` (`SafeAgents/Resp/Unfold.lean`).  The kernel evaluates its labels and
counts its 18 leaves; it checks that the tree is well formed, that every leaf is a history of the
model, and that there is no unary node and no branch of probability zero.
-/

namespace SafeAgents.Resp

/-! ### The view of the toy model, evaluated by the kernel -/

namespace Toy

open SafeAgents.Toy

/-- the opened movers: both players (the ambiguity agent always gives ambiguity nodes).
The result is the indicator on the movers `Mv` (its unnamed argument is the mover): true at `h`
and `r`. -/
def opened : Mv → Bool := fun i => decide (i = Mv.h) || decide (i = Mv.r)

/-- only the human opened; the robot is closed by its policy in `prof`.
The result is the indicator on the movers `Mv` (its unnamed argument is the mover): true at `h`
only. -/
def openedH : Mv → Bool := fun i => decide (i = Mv.h)

/-- the labels of the view: the robot's label at `s1` and the single human label.
It states `occLabels game opened .s0 = [(.eR, .s1), (.eH, .sL)]`, by kernel evaluation.  It has
no parameters. -/
theorem toy_occLabels : occLabels game opened .s0 = [(.eR, .s1), (.eH, .sL)] := by
  decide +kernel

/-- the view of the toy model is well formed in the library's sense (by the kernel).
It states `(treeView game opened prof .s0).WF`.  It has no parameters. -/
theorem toy_treeView_wf : (treeView game opened prof .s0).WF := by decide +kernel

/-- the same as an instance of `treeView_wf`; the label condition for the opened players is
checked by the kernel.
It has no parameters. -/
theorem toy_treeView_wf_inst : (treeView game opened prof .s0).WF :=
  treeView_wf game opened prof .s0 game_wf prof_isPolicy
    ((game.noAbsentMindednessB_iff game_wf.rank_lt opened .s0).1 (by decide +kernel))

/-- 18 leaves: two selections of the ambiguity agent times nine histories.
It states that the positions `q` of the view with `q.outcome?.isSome` are 18, by kernel
evaluation.  It has no parameters. -/
theorem toy_treeView_leaves :
    ((allPos (treeView game opened prof .s0)).filter fun q =>
      (Responsibility.Path.outcome? q).isSome).length = 18 := by
  decide +kernel

/-- every leaf is a history of the game form (by the kernel, through `mem_histories`).

* `q`: the position of the view, with the unnamed hypothesis that it is listed by `allPos`

The statement goes on with the outcome `h` at `q`, a list of moves, and the unnamed hypothesis
`q.outcome? = some h`; the result is `game.IsHistory .s0 h`. -/
theorem toy_treeView_leaves_hist :
    ∀ q ∈ allPos (treeView game opened prof .s0), ∀ h, q.outcome? = some h →
      game.IsHistory .s0 h := by
  have hb : ((allPos (treeView game opened prof .s0)).all fun q =>
      match q.outcome? with
      | some h => decide (h ∈ game.histories (game.rank .s0) .s0)
      | none => true) = true := by decide +kernel
  intro q hq h hh
  have hq' := List.all_eq_true.1 hb q hq
  rw [hh] at hq'
  exact ((game.mem_histories _ _ h).1 (of_decide_eq_true hq')).1

/-- the view has no unary node and no branch of probability zero (by the kernel).
It states `noUnaryB = true` and `posB = true` for the view, by kernel evaluation.  It has no
parameters. -/
theorem toy_treeView_noUnary_posProb :
    (treeView game opened prof .s0).noUnaryB = true ∧
      posB (treeView game opened prof .s0) = true := by
  decide +kernel

end Toy

end SafeAgents.Resp
