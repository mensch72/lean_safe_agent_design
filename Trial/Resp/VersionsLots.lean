import SafeAgents.Resp.Apply
import Responsibility.Results.Recursion

/-!
# All players together, history by history: what they bear and what the lots add

`viewRb_lbods_allAgents` (`SafeAgents/Resp/ApplyVoid.lean`) says: if nothing is uncertain besides
the choices, all players together bear exactly 1 for an event that has happened and that they could
have avoided (variant 1 of the responsibility library). This file allows lots and ambiguity. Let
`γ(v)` be the least chance of the event that all players can reach together from the node `v`, in
the best case over what is ambiguous (`Responsibility.gammaT`; it does not depend on the group).

* **`shares_add_up`: along each history, `1(event) − γ(start)` is what all players bear together,
  plus the changes of `γ` at the lots, plus its changes at the ambiguity nodes.** So for an event
  that has happened, what is missing to 1 is `γ(start)` plus these two parts (`share_gap_eq`).
  `view_shares_add_up` says the same of the tree of a model.
* **`share_gap_eq_lots`**: if nothing is ambiguous and all players together could have avoided the
  event for sure, what is missing to 1 is exactly the part due to the lots.
* The part due to ambiguity is never negative (`doubtSum_nonneg`).

Whether the part due to the lots has the mean 0 is the subject of
`Trial/Resp/VersionsLotsMean.lean`: it does if every lot shows in what is decided after it.

Definitions: `isLot`, `isDoubt`, `stepSum`, `lotSum`, `doubtSum`, `NoDoubt`.
-/

namespace SafeAgents.Resp

open Responsibility (Sig GTree Step Path Res Ix OwnerMap Event Occ gammaT like Rb_lbods
  allAgents)

section Tree

variable {K : Type} {S : Sig} {O I : Type}

/-! ### Sums over the steps of one kind -/

/-- whether a node is a lot (a chance node).

* `K`, `S`, `O`: the scalars, the information sets with their actions, the ends (implicit)
* the tree: the node with what is below it

The result is a truth value. -/
def isLot : GTree S O K → Bool
  | .chance _ _ _ => true
  | _ => false

/-- whether a node is one of ambiguity.

* `K`, `S`, `O`: the scalars, the information sets with their actions, the ends (implicit)
* the tree: the node with what is below it

The result is a truth value. -/
def isDoubt : GTree S O K → Bool
  | .ambiguity _ _ => true
  | _ => false

/-- **The sum of the changes of a number along a history, at the nodes of one kind.**

* `K`, `[Field K]`, `S`, `O`: the scalars, the information sets with their actions, the ends
  (implicit)
* `sel`: the kind of node
* `f`: the number at each node
* `t`: the tree (implicit)
* `q`: the history, from the root of `t`

The result is a scalar. -/
def stepSum [Field K] (sel : GTree S O K → Bool) (f : GTree S O K → K) {t : GTree S O K}
    (q : Path t) : K :=
  (q.prefixes.map fun x => if sel x.1.subtree then f x.2.target - f x.1.subtree else 0).sum

/-- the first step and the rest of the history.

* `K`, `[Field K]`, `S`, `O`: the scalars, the information sets with their actions, the ends
  (implicit)
* `sel`, `f`: the kind of node and the number
* `t`: the tree (implicit)
* `s`, `q`: the first step and the rest of the history

The result is the equation. -/
theorem stepSum_cons [Field K] (sel : GTree S O K → Bool) (f : GTree S O K → K) {t : GTree S O K}
    (s : Step t) (q : Path s.target) : stepSum sel f (.cons s q) =
      (if sel t then f s.target - f t else 0) + stepSum sel f q := by
  rw [stepSum, Path.prefixes, List.map_cons, List.sum_cons, List.map_map]
  rfl

/-- **The changes at the three kinds of nodes add up to the whole change.**

* `K`, `[Field K]`, `S`, `O`: the scalars, the information sets with their actions, the ends
  (implicit)
* `f`: the number at each node
* `t`: the tree (implicit)
* `q`: the history

The result is the equation. -/
theorem stepSum_three [Field K] (f : GTree S O K → K) : ∀ {t : GTree S O K} (q : Path t),
    stepSum GTree.isDecision f q + stepSum isLot f q + stepSum isDoubt f q = f q.subtree - f t
  | _, .here => by simp [stepSum, Path.prefixes]
  | _, .cons s q => by
    have ih := stepSum_three f q
    rw [stepSum_cons, stepSum_cons, stepSum_cons, Path.subtree_cons]
    cases s <;> simp only [GTree.isDecision, isLot, isDoubt, Bool.false_eq_true, ite_true,
      ite_false] <;> linear_combination ih

/-! ### What is borne and what the lots add -/

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq I]

/-- **What the lots add along a history**: the sum of the changes of the least chance of the event,
over the lots of the history.

* `[Field K]`, `[LinearOrder K]`: the scalars are a field with an order
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`: who decides in each information set
* `G`: a group; the least chance does not depend on it
* `ε`: the event
* `t`: the tree (implicit)
* `q`: the history
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is a scalar; it may be negative. -/
def lotSum (ag : OwnerMap S I) (G : Responsibility.Group I) (ε : Event O) [DecidablePred ε]
    {t : GTree S O K} (q : Path t) : K := stepSum isLot (gammaT ag G ε) q

/-- **What ambiguity adds along a history**: the same sum over the ambiguity nodes.

* `[Field K]`, `[LinearOrder K]`: the scalars are a field with an order
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `G`, `ε`: as in `lotSum`
* `t`: the tree (implicit)
* `q`: the history
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is a scalar. -/
def doubtSum (ag : OwnerMap S I) (G : Responsibility.Group I) (ε : Event O) [DecidablePred ε]
    {t : GTree S O K} (q : Path t) : K := stepSum isDoubt (gammaT ag G ε) q

/-- what all players bear together in variant 1 is the sum of the changes at all decisions.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `ε`: who decides in each information set, and the event
* `t`: the tree (implicit)
* `q`: the history
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the equation. -/
theorem all_eq_stepSum (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε] {t : GTree S O K}
    (q : Path t) : Rb_lbods ag (allAgents ag S) ε t q =
      stepSum GTree.isDecision (gammaT ag (allAgents ag S) ε) q := by
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  have h : x.1.subtree.isGdec ag (allAgents ag S) = x.1.subtree.isDecision := by
    cases hd : x.1.subtree.isDecision with
    | true => exact Responsibility.isGdec_allAgents_of_isDecision ag _ hd
    | false =>
      generalize x.1.subtree = u at hd
      cases u <;> simp_all [GTree.isDecision, GTree.isGdec]
  rw [h]
  rfl

/-- **Along each history, `1(event) − γ(start)` is what all players bear together, plus what the
lots add, plus what ambiguity adds.**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `ε`: who decides in each information set, and the event
* `t`: the tree (implicit)
* `q`, `o`, `hq`: a whole history and its end (the second implicit)
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the equation. -/
theorem shares_add_up (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε] {t : GTree S O K}
    (q : Path t) {o : O} (hq : q.outcome? = some o) :
    Rb_lbods ag (allAgents ag S) ε t q + lotSum ag (allAgents ag S) ε q +
      doubtSum ag (allAgents ag S) ε q =
        (if ε o then 1 else 0) - gammaT ag (allAgents ag S) ε t := by
  rw [all_eq_stepSum, lotSum, doubtSum, stepSum_three]
  have h : q.subtree = .outcome o := by
    simp only [Path.outcome?] at hq
    split at hq
    · next o' h => rw [h, Option.some.inj hq]
    · exact absurd hq (by simp)
  rw [h, Responsibility.gammaT_outcome]

/-- **What is missing to 1, for an event that has happened**: the chance that nobody could have
avoided, plus what the lots add, plus what ambiguity adds.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `ε`: who decides in each information set, and the event
* `t`: the tree (implicit)
* `q`, `o`, `hq`, `ho`: a whole history whose end lies in the event (`o` implicit)
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the equation. -/
theorem share_gap_eq (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε] {t : GTree S O K}
    (q : Path t) {o : O} (hq : q.outcome? = some o) (ho : ε o) :
    1 - Rb_lbods ag (allAgents ag S) ε t q = gammaT ag (allAgents ag S) ε t +
      lotSum ag (allAgents ag S) ε q + doubtSum ag (allAgents ag S) ε q := by
  have h := shares_add_up ag ε q hq
  rw [ite_eq_left ho] at h
  linear_combination -h

/-- **A tree without ambiguity.**

* `K`, `S`, `O`: the scalars, the information sets with their actions, the ends (implicit)
* the tree

The result is a proposition. -/
def NoDoubt : GTree S O K → Prop
  | .outcome _ => True
  | .decision _ child => ∀ a, NoDoubt (child a)
  | .ambiguity _ _ => False
  | .chance _ _ child => ∀ i, NoDoubt (child i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- on a tree without ambiguity nothing is added by it.

* `[Field K]`: the scalars are a field
* `K`, `S`, `O`: the scalars, the information sets with their actions, the ends (implicit)
* `f`: the number at each node
* `t`, `ht`: the tree (implicit), without ambiguity
* `q`: the history

The result is the equation. -/
theorem stepSum_doubt (f : GTree S O K → K) : ∀ {t : GTree S O K},
    NoDoubt t → ∀ q : Path t, stepSum isDoubt f q = 0
  | _, _, .here => by simp [stepSum, Path.prefixes]
  | _, ht, .cons (.dec a) q => by
    rw [stepSum_cons, ite_eq_right (by simp [isDoubt]), zero_add]
    exact stepSum_doubt f (ht a) q
  | _, ht, .cons (.amb i) q => ht.elim
  | _, ht, .cons (.chn i) q => by
    rw [stepSum_cons, ite_eq_right (by simp [isDoubt]), zero_add]
    exact stepSum_doubt f (ht i) q

/-- **The gap is exactly the part due to the lots**: for an event that has happened, that all
players together could have avoided for sure, on a tree without ambiguity.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `ε`: who decides in each information set, and the event
* `t`, `ht`, `h0`: the tree (implicit), without ambiguity, with the least chance 0
* `q`, `o`, `hq`, `ho`: a whole history whose end lies in the event (`o` implicit)
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the equation. -/
theorem share_gap_eq_lots (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε] {t : GTree S O K}
    (ht : NoDoubt t) (h0 : gammaT ag (allAgents ag S) ε t = 0) (q : Path t) {o : O}
    (hq : q.outcome? = some o) (ho : ε o) :
    1 - Rb_lbods ag (allAgents ag S) ε t q = lotSum ag (allAgents ag S) ε q := by
  rw [share_gap_eq ag ε q hq ho, h0, doubtSum, stepSum_doubt _ ht, zero_add, add_zero]

/-- **What ambiguity adds is never negative.**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `G`, `ε`: as in `lotSum`
* `t`: the tree (implicit)
* `q`: the history
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the inequality. -/
theorem doubtSum_nonneg (ag : OwnerMap S I) (G : Responsibility.Group I) (ε : Event O)
    [DecidablePred ε] : ∀ {t : GTree S O K} (q : Path t), 0 ≤ doubtSum ag G ε q
  | _, .here => by simp [doubtSum, stepSum, Path.prefixes]
  | _, .cons s q => by
    rw [doubtSum, stepSum_cons]
    refine add_nonneg ?_ (doubtSum_nonneg ag G ε q)
    cases s with
    | dec a => simp [isDoubt]
    | chn i => simp [isDoubt]
    | amb i =>
      simp only [isDoubt, ite_true]
      rw [Responsibility.gammaT_ambiguity_eq ag G ε]
      exact sub_nonneg.2 (Responsibility.lmin_le _ (Ix.mem_elems _ i))

end Tree

/-! ### The tree of a model -/

/-- **Along each history of a model, `1(event) − γ(start)` is what all players bear together, plus
what the lots add, plus what ambiguity adds.** The lots are the draws of events and signals, the
landings, and the choices of the players whose policy is taken as given.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `S`, `X`, `K`: the event kinds, signals and actions, the states, the scalars (implicit)
* `G`: the model
* `opened`: which players decide in the tree; the others follow `π`
* `π`: the policies
* `x₀`: the start state
* `ε`: the event, a property of histories
* `q`, `H`, `hq`: a whole history of the tree and its moves (the second implicit)
* `[DecidablePred ε]`: it can be decided whether the event has happened
* `[DecidableEq K]`, `[DecidableEq X]`: scalars and states can be compared

The result is the equation. -/
theorem view_shares_add_up {S : GameSig} {X K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K)
    (opened : S.M → Bool) (π : Profile S K) (x₀ : X) (ε : List (Move S X) → Prop) [DecidablePred ε]
    (q : Path (treeView G opened π x₀)) {H : List (Move S X)} (hq : q.outcome? = some H) :
    viewRb (Responsibility.lbods K) G opened π x₀ ε (allAgents (treeOwner S (occLabels G opened x₀))
        (treeSig S (occLabels G opened x₀))) q +
      lotSum (treeOwner S (occLabels G opened x₀)) (allAgents (treeOwner S (occLabels G opened x₀))
        (treeSig S (occLabels G opened x₀))) ε q +
      doubtSum (treeOwner S (occLabels G opened x₀)) (allAgents
        (treeOwner S (occLabels G opened x₀)) (treeSig S (occLabels G opened x₀))) ε q =
      (if ε H then 1 else 0) - gammaT (treeOwner S (occLabels G opened x₀)) (allAgents
        (treeOwner S (occLabels G opened x₀)) (treeSig S (occLabels G opened x₀))) ε
          (treeView G opened π x₀) :=
  shares_add_up (treeOwner S (occLabels G opened x₀)) ε q hq

end SafeAgents.Resp
