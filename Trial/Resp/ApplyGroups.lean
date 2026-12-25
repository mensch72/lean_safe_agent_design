import Trial.Resp.ApplyVoid
import Responsibility.Results.Open2Group

/-!
# Trial: the responsibility of two groups together on unfolded models (task 4.2)

* `view_GSA`, `view_GA`: for a measure with the library's axiom (GSA) or (GA), group
  subadditivity or additivity for disjoint groups, the statement holds on every view;
* `subadditive_odquws`: variant 3 is subadditive in the group, backward and forward
  (`odquws_GSA`);
* `additive_clbodm`: variant 0 is additive for disjoint groups, backward (`clbodm_GA`);
* `viewRb_lbods_mem_of_noUncertainty`: on a model without uncertainty the backward responsibility
  of variant 1 lies in [0, 1] for every group (`Rb_lbods_le_one_sub`).

This file is apart from the others because its library module is far from the root of the library:
`Responsibility/Results/Open2Group.lean` closes over 100 modules of the library, against 20 for the
other files of task 4.2.
-/

namespace SafeAgents.Resp

section Groups

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X] {R : Responsibility.RF K}
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **two groups together bear at most the sum of their responsibilities**, for a measure with the
library's axiom (GSA).

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq K]`, `[DecidableEq X]`: the equality tests of the view
* `R`: the measure
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`, `[DecidablePred ε]`: the outcome set and its decision
* `hR`: the hypothesis that `R` has (GSA)
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `hL`: the hypothesis that no label of an opened mover recurs on a history from `x₀`
* `Gr`, `Gr'`: the two groups
* `q`: a position of the view

The result is `R_b(Gr ∪ Gr'; q) ≤ R_b(Gr; q) + R_b(Gr'; q)` and the same for `R_f`. -/
theorem view_GSA (hR : R.GSA) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr Gr' : Responsibility.Group S.M)
    (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb R G opened π x₀ ε (Gr ∪ Gr') q ≤
        viewRb R G opened π x₀ ε Gr q + viewRb R G opened π x₀ ε Gr' q ∧
      viewRf R G opened π x₀ ε (Gr ∪ Gr') q ≤
        viewRf R G opened π x₀ ε Gr q + viewRf R G opened π x₀ ε Gr' q :=
  hR _ _ _ (treeView_wf G opened π x₀ hG hπ hL) ε Gr Gr' q

/-- **two disjoint groups together bear the sum of their responsibilities**, for a measure with
the library's axiom (GA).

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `R`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as
  in `view_GSA`
* `hR`: the hypothesis that `R` has (GA)
* `Gr`, `Gr'`, `hd`: the two groups and the hypothesis that they are disjoint
* `q`: a position of the view

The result is `R_b(Gr ∪ Gr'; q) = R_b(Gr; q) + R_b(Gr'; q)` and the same for `R_f`. -/
theorem view_GA (hR : R.GA) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) {Gr Gr' : Responsibility.Group S.M}
    (hd : Disjoint Gr Gr') (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb R G opened π x₀ ε (Gr ∪ Gr') q =
        viewRb R G opened π x₀ ε Gr q + viewRb R G opened π x₀ ε Gr' q ∧
      viewRf R G opened π x₀ ε (Gr ∪ Gr') q =
        viewRf R G opened π x₀ ε Gr q + viewRf R G opened π x₀ ε Gr' q :=
  hR _ _ _ (treeView_wf G opened π x₀ hG hπ hL) ε Gr Gr' hd q

/-- **variant 3 is subadditive in the group**, backward and forward.  The instance of `view_GSA`
for the library's `odquws_GSA`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `Gr`,
  `Gr'`, `q`: as in `view_GSA`

The result is that of `view_GSA` for the measure `odquws (ownerInfos K)` (variant 3). -/
theorem subadditive_odquws (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr Gr' : Responsibility.Group S.M) (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε (Gr ∪ Gr') q ≤
        viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q +
          viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr' q ∧
      viewRf (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε (Gr ∪ Gr') q ≤
        viewRf (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q +
          viewRf (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr' q :=
  view_GSA G opened π x₀ ε Responsibility.odquws_GSA hG hπ hL Gr Gr' q

/-- **variant 0 is additive for disjoint groups**, backward: at most one of two disjoint groups
is the strict cause of a play.  The instance of `view_GA` for the library's `clbodm_GA`; the
forward part is trivial, since the library sets the forward responsibility of variant 0 to 0.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `Gr`,
  `Gr'`, `hd`, `q`: as in `view_GA`

The result is `R_b(Gr ∪ Gr'; q) = R_b(Gr; q) + R_b(Gr'; q)` for the measure `clbodm K`
(variant 0). -/
theorem additive_clbodm (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    {Gr Gr' : Responsibility.Group S.M} (hd : Disjoint Gr Gr')
    (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb (Responsibility.clbodm K) G opened π x₀ ε (Gr ∪ Gr') q =
      viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr q +
        viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr' q :=
  (view_GA G opened π x₀ ε Responsibility.clbodm_GA hG hπ hL hd q).1

/-- a way in a tree without uncertainty takes no chance step.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `Sg`, `O`: the tree signature and the outcomes
* `t`: the tree
* the unnamed arguments: the hypothesis that `t` has no uncertainty, and a position of `t`

The result is `q.noChn = true`. -/
theorem noChn_of_noUncertainty {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Sg : Responsibility.Sig} {O : Type} :
    ∀ {t : Responsibility.GTree Sg O K} (_ : t.noUncertainty = true) (q : Responsibility.Path t),
      q.noChn = true
  | _, _, .here => rfl
  | .decision _ _, h, .cons (.dec a) q =>
      noChn_of_noUncertainty (Responsibility.GTree.noUncertainty_decision h a) q
  | .ambiguity _ _, h, .cons (.amb _) _ => nomatch h
  | .chance _ _ _, h, .cons (.chn _) _ => nomatch h

/-- **variant 1, backward: a value in [0, 1] on a model without uncertainty**, for every group
and every play.  From the library's telescoping bound `Rb_lbods_le_one_sub`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `view_GSA`
* `hN`: the hypothesis that the model has no uncertainty from `x₀` besides the choices of the
  opened movers
* `Gr`: the group
* `q`: a position of the view

The result is `R_b(Gr; q) ∈ [0, 1]` for the measure `lbods K` (variant 1). -/
theorem viewRb_lbods_mem_of_noUncertainty (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (hN : NoUncertainty G opened π x₀)
    (Gr : Responsibility.Group S.M) (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb (Responsibility.lbods K) G opened π x₀ ε Gr q ∈ Set.Icc (0 : K) 1 := by
  have hT := treeView_wf G opened π x₀ hG hπ hL
  refine ⟨viewRb_nonneg_lbods G opened π x₀ ε hG hπ hL Gr q, ?_⟩
  refine (Responsibility.Rb_lbods_le_one_sub _ Gr ε hT q fun x _ _ =>
    noChn_of_noUncertainty (treeView_noUncertainty G opened π hG hπ.1 hN) x.1).trans ?_
  exact sub_le_self _ (Responsibility.gammaT_nonneg _ Gr ε hT)

end Groups

end SafeAgents.Resp
