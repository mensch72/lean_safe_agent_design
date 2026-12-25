import Trial.Resp.Apply

/-!
# Trial: the axioms of the library for the variants 0 to 4 on unfolded models (task 4.2)

`Trial/Resp/Apply.lean` transfers an axiom of the responsibility library from a measure to its
values on models.  This file applies the transfer to the variants for which the library proves the
axiom over every linearly ordered field:

* `groupMonotone_variants`: larger groups bear no less backward responsibility (variants 0, 1;
  `clbodm_GSM`, `lbods_GSM`);
* `luck_variants`: luck after the last decision does not count (variants 0 to 4; `clbodm_BIL`,
  `lbods_BIL`, `quwods_BIL`, `odquws_BIL`, `odquwns_BIL`);
* `forward_of_label_quwods`, `forward_of_label_odquws`, `forward_of_label_odquwns`: the forward
  responsibility of a group at a decision node is a function of the label of the node (variants 2,
  3, 4; the group form of `quwods_FIU`, `odquws_FIU`, `odquwns_FIU`);
* `realised_lbods`, `realised_quwods`, `realised_odquwns`: forward responsibility is realised as
  backward responsibility in some play (variants 1, 2, 4; `lbods_MBF`, `quwods_MBF`,
  `odquwns_MBF`).

The library also shows, over ℚ, that (GSM) fails for the variants 2, 3 and 4, (FIU) for variant 1
and (MBF) for variant 3; nothing is claimed for them here.
-/

namespace SafeAgents.Resp

section Label

variable {K O : Type} {Sg : Responsibility.Sig} {T : Responsibility.GTree Sg O K}

/-- a value that is equal at nodes with equal labels is a function of the label.

* `K`, `O`, `Sg`: the scalars, the outcomes and the tree signature
* `T`: the tree
* `[Zero K]`: the default value 0, for a label that does not occur
* `F`: the value at the positions of `T`
* `h`: the hypothesis that `F` is equal at two decision nodes with the same label

The result is a function `f` of the labels with `F p = f y` for every decision node `p` with the
label `y`. -/
theorem exists_fun_of_label [Zero K] {F : Responsibility.Path T → K}
    (h : ∀ (p q : Responsibility.Path T) (y : Sg.Y), p.subtree.label? = some y →
      q.subtree.label? = some y → F p = F q) :
    ∃ f : Sg.Y → K, ∀ (p : Responsibility.Path T) (y : Sg.Y),
      p.subtree.label? = some y → F p = f y := by
  classical
  refine ⟨fun y => if hy : ∃ p : Responsibility.Path T, p.subtree.label? = some y then
    F hy.choose else 0, fun p y hp => ?_⟩
  have hy : ∃ p : Responsibility.Path T, p.subtree.label? = some y := ⟨p, hp⟩
  show _ = dite _ _ _
  rw [dite_eq_left hy]
  exact h p _ y hp hy.choose_spec

end Label

section Variants

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **variants 0 and 1: larger groups bear no less backward responsibility** for every play.
From the library's `clbodm_GSM` and `lbods_GSM`.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq K]`, `[DecidableEq X]`: the equality tests of the view
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`, `[DecidablePred ε]`: the outcome set and its decision
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `hL`: the hypothesis that no label of an opened mover recurs on a history from `x₀`
* `Gr`, `Gr'`, `hsub`: the smaller and the larger group and the hypothesis `Gr ⊆ Gr'`
* `q`: a position of the view

The result is `R_b(Gr; q) ≤ R_b(Gr'; q)` for the measures `clbodm K` (variant 0) and `lbods K`
(variant 1). -/
theorem groupMonotone_variants (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) {Gr Gr' : Responsibility.Group S.M} (hsub : Gr ⊆ Gr')
    (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr q ≤
        viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr' q ∧
      viewRb (Responsibility.lbods K) G opened π x₀ ε Gr q ≤
        viewRb (Responsibility.lbods K) G opened π x₀ ε Gr' q :=
  ⟨(view_GSM G opened π x₀ ε Responsibility.clbodm_GSM hG hπ hL hsub q).1,
    (view_GSM G opened π x₀ ε Responsibility.lbods_GSM hG hπ hL hsub q).1⟩

/-- **variants 0 to 4: luck after the last decision does not count.**  Two plays through the same
decision nodes with the same choices carry the same backward responsibility.  From the library's
`clbodm_BIL`, `lbods_BIL`, `quwods_BIL`, `odquws_BIL`, `odquwns_BIL`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `groupMonotone_variants`
* `Gr`: the group
* `q`, `q'`, `hq`, `hq'`: two positions of the view and the hypotheses that they are leaves
* `h`: the hypothesis that the decision nodes on the ways to them, with the choices taken there,
  are the same

The result is `R_b(Gr; q) = R_b(Gr; q')` for each of the measures `clbodm K`, `lbods K`,
`quwods (ownerInfos K)`, `odquws (ownerInfos K)`, `odquwns (ownerInfos K)` (variants 0 to 4). -/
theorem luck_variants (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (q q' : Responsibility.Path (treeView G opened π x₀)) (hq : q.subtree.isOutcome = true)
    (hq' : q'.subtree.isOutcome = true) (h : q.decPrefixes = q'.decPrefixes) :
    viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr q =
        viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr q' ∧
      viewRb (Responsibility.lbods K) G opened π x₀ ε Gr q =
        viewRb (Responsibility.lbods K) G opened π x₀ ε Gr q' ∧
      viewRb (Responsibility.quwods (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q =
        viewRb (Responsibility.quwods (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q' ∧
      viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q =
        viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q' ∧
      viewRb (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q =
        viewRb (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q' :=
  ⟨view_BIL G opened π x₀ ε Responsibility.clbodm_BIL hG hπ hL Gr q q' hq hq' h,
    view_BIL G opened π x₀ ε Responsibility.lbods_BIL hG hπ hL Gr q q' hq hq' h,
    view_BIL G opened π x₀ ε (Responsibility.quwods_BIL _) hG hπ hL Gr q q' hq hq' h,
    view_BIL G opened π x₀ ε (Responsibility.odquws_BIL _) hG hπ hL Gr q q' hq hq' h,
    view_BIL G opened π x₀ ε (Responsibility.odquwns_BIL _) hG hπ hL Gr q q' hq hq' h⟩

/-- **variant 2: the forward responsibility of a group at a decision node is a function of the
label of the node**, that is, of the event type and the information state of the mover.  From the
library's `Rf_quwods_ownerInfo_congr`; no hypothesis on the model is needed.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`: as in
  `groupMonotone_variants`
* `Gr`: the group, not necessarily the mover alone

The result is a function `f` with `R_f(Gr; p) = f l` for every decision node `p` of the view with
the label `l`, for the measure `quwods (ownerInfos K)` (variant 2). -/
theorem forward_of_label_quwods (Gr : Responsibility.Group S.M) :
    ∃ f : (treeSig S (occLabels G opened x₀)).Y → K,
      ∀ (p : Responsibility.Path (treeView G opened π x₀)) l, p.subtree.label? = some l →
        viewRf (Responsibility.quwods (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p = f l :=
  exists_fun_of_label fun _ _ _ hp hq => Responsibility.Rf_quwods_ownerInfo_congr _ Gr ε hp hq

/-- **variant 3: the forward responsibility of a group at a decision node is a function of the
label of the node.**  From the library's `Rf_odquws_ownerInfo_congr`; no hypothesis on the model
is needed.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`: as in
  `groupMonotone_variants`
* `Gr`: the group, not necessarily the mover alone

The result is a function `f` with `R_f(Gr; p) = f l` for every decision node `p` of the view with
the label `l`, for the measure `odquws (ownerInfos K)` (variant 3). -/
theorem forward_of_label_odquws (Gr : Responsibility.Group S.M) :
    ∃ f : (treeSig S (occLabels G opened x₀)).Y → K,
      ∀ (p : Responsibility.Path (treeView G opened π x₀)) l, p.subtree.label? = some l →
        viewRf (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p = f l :=
  exists_fun_of_label fun _ _ _ hp hq => Responsibility.Rf_odquws_ownerInfo_congr _ Gr ε hp hq

/-- **variant 4: the forward responsibility of a group at a decision node is a function of the
label of the node.**  From the library's `Rf_odquwns_ownerInfo_congr`; no hypothesis on the model
is needed.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`: as in
  `groupMonotone_variants`
* `Gr`: the group, not necessarily the mover alone

The result is a function `f` with `R_f(Gr; p) = f l` for every decision node `p` of the view with
the label `l`, for the measure `odquwns (ownerInfos K)` (variant 4). -/
theorem forward_of_label_odquwns (Gr : Responsibility.Group S.M) :
    ∃ f : (treeSig S (occLabels G opened x₀)).Y → K,
      ∀ (p : Responsibility.Path (treeView G opened π x₀)) l, p.subtree.label? = some l →
        viewRf (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p = f l :=
  exists_fun_of_label fun _ _ _ hp hq => Responsibility.Rf_odquwns_ownerInfo_congr _ Gr ε hp hq

/-- **variant 1: forward responsibility is realised in some play.**  The instance of `view_MBF`
for the library's `lbods_MBF`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `groupMonotone_variants`
* `Gr`, `p`, `hp`: a group, a position of the view and the hypothesis that its node is a decision
  node of a member of the group

The result is that of `view_MBF` for the measure `lbods K` (variant 1): a play `H` after the node
with `R_f(Gr; p) ≤ R_b(Gr; H)`. -/
theorem realised_lbods (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) (p : Responsibility.Path (treeView G opened π x₀))
    (hp : p.subtree.isGdec (treeOwner S (occLabels G opened x₀)) Gr = true) :
    ∃ (H : List (Move S X)) (q : Responsibility.Path p.subtree),
      G.IsHistory x₀ H ∧ G.isTerminal (EventGameForm.endState x₀ H) = true ∧
        (p.append q).outcome? = some H ∧
        viewRf (Responsibility.lbods K) G opened π x₀ ε Gr p ≤
          viewRb (Responsibility.lbods K) G opened π x₀ ε Gr (p.append q) :=
  view_MBF G opened π x₀ ε Responsibility.lbods_MBF hG hπ hL Gr p hp

/-- **variant 2: forward responsibility is realised in some play.**  The instance of `view_MBF`
for the library's `quwods_MBF`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `groupMonotone_variants`
* `Gr`, `p`, `hp`: as in `realised_lbods`

The result is that of `view_MBF` for the measure `quwods (ownerInfos K)` (variant 2). -/
theorem realised_quwods (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) (p : Responsibility.Path (treeView G opened π x₀))
    (hp : p.subtree.isGdec (treeOwner S (occLabels G opened x₀)) Gr = true) :
    ∃ (H : List (Move S X)) (q : Responsibility.Path p.subtree),
      G.IsHistory x₀ H ∧ G.isTerminal (EventGameForm.endState x₀ H) = true ∧
        (p.append q).outcome? = some H ∧
        viewRf (Responsibility.quwods (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p ≤
          viewRb (Responsibility.quwods (Responsibility.ownerInfos K)) G opened π x₀ ε Gr
            (p.append q) :=
  view_MBF G opened π x₀ ε (Responsibility.quwods_MBF _) hG hπ hL Gr p hp

/-- **variant 4: forward responsibility is realised in some play.**  The instance of `view_MBF`
for the library's `odquwns_MBF`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `groupMonotone_variants`
* `Gr`, `p`, `hp`: as in `realised_lbods`

The result is that of `view_MBF` for the measure `odquwns (ownerInfos K)` (variant 4). -/
theorem realised_odquwns (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) (p : Responsibility.Path (treeView G opened π x₀))
    (hp : p.subtree.isGdec (treeOwner S (occLabels G opened x₀)) Gr = true) :
    ∃ (H : List (Move S X)) (q : Responsibility.Path p.subtree),
      G.IsHistory x₀ H ∧ G.isTerminal (EventGameForm.endState x₀ H) = true ∧
        (p.append q).outcome? = some H ∧
        viewRf (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p ≤
          viewRb (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr
            (p.append q) :=
  view_MBF G opened π x₀ ε (Responsibility.odquwns_MBF _) hG hπ hL Gr p hp

end Variants

end SafeAgents.Resp
