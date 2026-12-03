import Responsibility.Tree

set_option linter.unusedSectionVars false

/-!
# Information models

When a group `G` evaluates its situation at a node `p`, it may be unable to tell `p` apart
from other nodes.  The paper models this by the information set of the agent acting at `p`
(a scenario may have any node `v_ζ ~ v` as its "true node").  Since this choice is
debatable for groups (Plan, finding F8), we make it a parameter: an `InfoModel` assigns to
every tree, group and position the list of positions the group cannot distinguish from it.
Two instances are provided:

* `ownerInfo` — the paper's model: the owner's information set (all positions with the same
  label), or just `p` itself at non-decision nodes;
* `groupRecall` — additionally requires that the group's own past actions agree, i.e. the
  sequence of (label, action) pairs at `G`'s decision nodes along the two histories is the
  same ("perfect recall" at the group level).

Both lists always contain `p` itself, which is all the value functions need.
-/

namespace Responsibility

variable {I : Type} {S : Sig} {O : Type} {K : Type}

/-- Which positions a group cannot distinguish from a given position. -/
structure InfoModel (I : Type) (S : Sig) (O : Type) (K : Type) where
  /-- the positions indistinguishable from `p` for group `G` (with agents `ag`) in tree `T` -/
  cls : (T : GTree S O K) → (S.Y → I) → Finset I → Path T → List (Path T)
  self_mem : ∀ T ag G p, p ∈ cls T ag G p

theorem InfoModel.cls_ne_nil (IM : InfoModel I S O K) (T : GTree S O K) (ag : OwnerMap S I) (G : Group I)
    (p : Path T) : IM.cls T ag G p ≠ [] :=
  List.ne_nil_of_mem (IM.self_mem T ag G p)

/-- The paper's model: the information set of the node's owner. -/
def ownerInfo : InfoModel I S O K where
  cls T _ _ p := p :: (match p.subtree.label? with
    | some y => positionsWithLabel y T
    | none => [])
  self_mem _ _ _ _ := List.mem_cons_self

/-- the (label, action) pairs at `G`'s decision nodes along a path -/
def Path.gHist [DecidableEq I] (ag : OwnerMap S I) (G : Group I) :
    {t : GTree S O K} → Path t → List (Σ y : S.Y, S.Act y)
  | _, .here => []
  | .decision y _, .cons (.dec a) p =>
      (if ag y ∈ G then [⟨y, a⟩] else []) ++ p.gHist ag G
  | .ambiguity _ _, .cons (.amb _) p => p.gHist ag G
  | .chance _ _ _, .cons (.chn _) p => p.gHist ag G

/-- Group recall: the owner's information set, restricted to positions with the same
history of the group's own actions. -/
def groupRecall [DecidableEq I] : InfoModel I S O K where
  cls T ag G p := p :: ((match p.subtree.label? with
    | some y => positionsWithLabel y T
    | none => []).filter fun q => q.gHist ag G = p.gHist ag G)
  self_mem _ _ _ _ := List.mem_cons_self

end Responsibility
