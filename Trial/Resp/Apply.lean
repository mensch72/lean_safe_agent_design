import Trial.Resp.UnfoldReach
import Responsibility.Results.NRV
import Responsibility.Results.FIU

/-!
# Trial: theorems of the responsibility library on unfolded models (task 4.2)

The responsibility library proves its theorems for every well-formed tree over a linearly ordered
field.  The tree view of a well-formed model, a policy and a start state from which no label of an
opened mover recurs is such a tree (`treeView_wf`), so the theorems hold for models.  The main
measure is an open question (C4): every statement names its measure, the variants 0 to 4 of
`Responsibility/RF.lean` come first, and none is chosen.

* `viewRb`, `viewRf`: backward and forward responsibility in the view, for any measure `R`;
* `view_GSM`, `view_BIL`, `view_FIU`, `view_MBF`: one lemma per axiom of the library: if `R` has
  the axiom, the statement holds on every view.  The instances for the variants follow;
* the range of the variants: forward responsibility lies in [0, 1] (`viewRf_mem_lbods` and
  others), and backward responsibility is not negative (`viewRb_nonneg_lbods` and others).

The variants 2, 3 and 4 are read with the information sets of the owner (`ownerInfos K`).
-/

namespace SafeAgents.Resp

section Defs

variable {S : GameSig} {X K : Type} [Field K] [DecidableEq K] [DecidableEq X]

/-- **Backward responsibility on a model**: the library's backward responsibility of the measure
`R`, evaluated in the tree view.
Mathematically `R_b(Gr, ε; q)` in the tree `treeView G opened π x₀`, where the owner of a label is
the mover of its event type.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the equality tests of the
  view
* `R`: the measure, a responsibility function of the library (for example `lbods K`, variant 1)
* `G`: the finite model
* `opened`: the opened movers, who choose in the tree
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`: the outcome set, a set of histories (the bad outcomes)
* `[DecidablePred ε]`: the decision of `ε`
* `Gr`: the group of movers whose responsibility is measured
* `q`: a position of the view, in the main use a leaf, which stands for a play

The result is an element of `K`. -/
abbrev viewRb (R : Responsibility.RF K) (G : EventGameForm S X K) (opened : S.M → Bool)
    (π : Profile S K) (x₀ : X) (ε : List (Move S X) → Prop) [DecidablePred ε]
    (Gr : Responsibility.Group S.M) (q : Responsibility.Path (treeView G opened π x₀)) : K :=
  R.Rb (treeSig S (occLabels G opened x₀)) (treeOwner S (occLabels G opened x₀))
    (treeView G opened π x₀) ε Gr q

/-- **Forward responsibility on a model**: the library's forward responsibility of the measure
`R`, evaluated in the tree view.
Mathematically `R_f(Gr, ε; p)` in the tree `treeView G opened π x₀`.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the equality tests of the
  view
* `R`: the measure, a responsibility function of the library
* `G`: the finite model
* `opened`: the opened movers, who choose in the tree
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`: the outcome set, a set of histories (the bad outcomes)
* `[DecidablePred ε]`: the decision of `ε`
* `Gr`: the group of movers whose responsibility is measured
* `p`: a position of the view, in the main use a decision node of a member of the group

The result is an element of `K`. -/
abbrev viewRf (R : Responsibility.RF K) (G : EventGameForm S X K) (opened : S.M → Bool)
    (π : Profile S K) (x₀ : X) (ε : List (Move S X) → Prop) [DecidablePred ε]
    (Gr : Responsibility.Group S.M) (p : Responsibility.Path (treeView G opened π x₀)) : K :=
  R.Rf (treeSig S (occLabels G opened x₀)) (treeOwner S (occLabels G opened x₀))
    (treeView G opened π x₀) ε Gr p

end Defs

/-! ### One lemma per axiom of the library -/

section Axioms

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X] {R : Responsibility.RF K}
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **larger groups bear no less responsibility**, for a measure with the library's axiom (GSM).

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq K]`, `[DecidableEq X]`: the equality tests of the view
* `R`: the measure
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`, `[DecidablePred ε]`: the outcome set and its decision
* `hR`: the hypothesis that `R` has (GSM)
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `hL`: the hypothesis that no label of an opened mover recurs on a history from `x₀`
* `Gr`, `Gr'`: the smaller and the larger group
* `hsub`: the hypothesis `Gr ⊆ Gr'`
* `q`: a position of the view

The result is `R_b(Gr; q) ≤ R_b(Gr'; q)` and `R_f(Gr; q) ≤ R_f(Gr'; q)` in the view. -/
theorem view_GSM (hR : R.GSM) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) {Gr Gr' : Responsibility.Group S.M} (hsub : Gr ⊆ Gr')
    (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb R G opened π x₀ ε Gr q ≤ viewRb R G opened π x₀ ε Gr' q ∧
      viewRf R G opened π x₀ ε Gr q ≤ viewRf R G opened π x₀ ε Gr' q :=
  hR _ _ _ (treeView_wf G opened π x₀ hG hπ hL) ε Gr Gr' hsub q

/-- **luck after the last decision does not count**, for a measure with the library's axiom
(BIL): two plays through the same decision nodes with the same choices carry the same backward
responsibility.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `R`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as
  in `view_GSM`
* `hR`: the hypothesis that `R` has (BIL)
* `Gr`: the group
* `q`, `q'`: two positions of the view
* `hq`, `hq'`: the hypotheses that they are leaves
* `h`: the hypothesis that the decision nodes on the ways to them, with the choices taken there,
  are the same

The result is `R_b(Gr; q) = R_b(Gr; q')` in the view. -/
theorem view_BIL (hR : R.BIL) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (q q' : Responsibility.Path (treeView G opened π x₀)) (hq : q.subtree.isOutcome = true)
    (hq' : q'.subtree.isOutcome = true) (h : q.decPrefixes = q'.decPrefixes) :
    viewRb R G opened π x₀ ε Gr q = viewRb R G opened π x₀ ε Gr q' :=
  hR _ _ _ (treeView_wf G opened π x₀ hG hπ hL) ε Gr q q' hq hq' h

/-- **the forward responsibility of a single mover depends on its label only**, for a measure
with the library's axiom (FIU): there is a function of the label (event type and information
state) that gives it at every node of the mover.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `R`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as
  in `view_GSM`
* `hR`: the hypothesis that `R` has (FIU)

The result is a function `f` from labels to scalars with `R_f({owner of l}; p) = f l` for every
position `p` of the view that is a decision node with the label `l`. -/
theorem view_FIU (hR : R.FIU) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) :
    ∃ f : S.Label → K, ∀ (p : Responsibility.Path (treeView G opened π x₀))
      (l : (treeSig S (occLabels G opened x₀)).Y), p.subtree.label? = some l →
        viewRf R G opened π x₀ ε {S.owner l.1.1} p = f l.1 := by
  classical
  refine ⟨fun l => if h : ∃ p : Responsibility.Path (treeView G opened π x₀),
      ∃ l' : (treeSig S (occLabels G opened x₀)).Y, p.subtree.label? = some l' ∧ l'.1 = l then
    viewRf R G opened π x₀ ε {S.owner l.1} h.choose else 0, fun p l hp => ?_⟩
  have h : ∃ p : Responsibility.Path (treeView G opened π x₀),
      ∃ l' : (treeSig S (occLabels G opened x₀)).Y, p.subtree.label? = some l' ∧ l'.1 = l.1 :=
    ⟨p, l, hp, rfl⟩
  show _ = dite _ _ _
  rw [dite_eq_left h]
  obtain ⟨l', h1, h2⟩ := h.choose_spec
  obtain rfl : l' = l := Subtype.ext h2
  exact hR _ (treeOwner S (occLabels G opened x₀)) _ (treeView_wf G opened π x₀ hG hπ hL) ε _ l'
    _ _ hp h1 rfl

/-- **forward responsibility is realised in some play**, for a measure with the library's axiom
(MBF): after a decision node of the group there is a play of the model in which the group's
backward responsibility is at least its forward responsibility at the node.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `R`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as
  in `view_GSM`
* `hR`: the hypothesis that `R` has (MBF)
* `Gr`: the group
* `p`: a position of the view
* `hp`: the hypothesis that the node at `p` is a decision node of a member of the group

The result is a history `H` of `G` from `x₀` that ends in a terminal state, and a position `q`
below `p` that is the leaf of `H`, with `R_f(Gr; p) ≤ R_b(Gr; H)`. -/
theorem view_MBF (hR : R.MBF) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (p : Responsibility.Path (treeView G opened π x₀))
    (hp : p.subtree.isGdec (treeOwner S (occLabels G opened x₀)) Gr = true) :
    ∃ (H : List (Move S X)) (q : Responsibility.Path p.subtree),
      G.IsHistory x₀ H ∧ G.isTerminal (EventGameForm.endState x₀ H) = true ∧
        (p.append q).outcome? = some H ∧
        viewRf R G opened π x₀ ε Gr p ≤ viewRb R G opened π x₀ ε Gr (p.append q) := by
  obtain ⟨σ, q, ho, -, hle⟩ := hR _ _ _ (treeView_wf G opened π x₀ hG hπ hL) ε Gr p hp
  obtain ⟨H, hH⟩ : ∃ H, (p.append q).outcome? = some H := by
    unfold Responsibility.Path.outcome?
    rw [Responsibility.Path.subtree_append]
    revert ho
    cases q.subtree <;> simp [Responsibility.GTree.isOutcome]
  exact ⟨H, q, treeView_leaves G opened π x₀ hπ.1 _ H hH,
    treeView_terminal G opened π x₀ hG hπ _ H hH, hH, hle⟩

end Axioms

/-! ### The range of the variants -/

section Tree

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Sg : Responsibility.Sig}
  {O I : Type} [DecidableEq I] (ag : Responsibility.OwnerMap Sg I) (Gr : Responsibility.Group I)
  (ε : O → Prop) [DecidablePred ε] {T : Responsibility.GTree Sg O K}

/-- the greatest value over the steps at a node lies in [0, 1] if all values do.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `Sg`, `O`, `T`: the tree signature, the outcomes and the tree
* `Δ`: a value for every step from every node of the tree
* `p`: the position of a node
* `h`: the hypothesis that the values at `p` lie in [0, 1]

The result is `stepMax T Δ p ∈ [0, 1]` for the library's `stepMax` (0 at a leaf). -/
theorem stepMax_mem_Icc (Δ : (q : Responsibility.Path T) → Responsibility.Step q.subtree → K)
    (p : Responsibility.Path T) (h : ∀ s, Δ p s ∈ Set.Icc (0 : K) 1) :
    Responsibility.stepMax T Δ p ∈ Set.Icc (0 : K) 1 := by
  unfold Responsibility.stepMax
  rcases eq_or_ne (Responsibility.Step.all p.subtree) [] with h0 | h0
  · rw [h0]
    exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨Responsibility.lmax_nonneg _ h0 fun s _ => (h s).1,
      Responsibility.lmax_le_one _ h0 fun s _ => (h s).2⟩

/-- every step from a decision node is a decision.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `t`: the tree
* `h`: the hypothesis that the root of `t` is a decision node
* `s`: a step from the root

The result is `s.isDec = true`. -/
theorem isDec_of_isDecision {K O : Type} {Sg : Responsibility.Sig}
    {t : Responsibility.GTree Sg O K} (h : t.isDecision = true) (s : Responsibility.Step t) :
    s.isDec = true := by
  cases s with
  | dec a => rfl
  | amb i => simp [Responsibility.GTree.isDecision] at h
  | chn i => simp [Responsibility.GTree.isDecision] at h

/-- the increase in guaranteed likelihood by a decision lies in [0, 1].

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `Sg`, `O`, `I`, `[DecidableEq I]`: the tree signature, the outcomes and the agents
* `ag`, `Gr`: the owner map and the group
* `ε`, `[DecidablePred ε]`: the event and its decision
* `T`: the tree
* `hT`: the hypothesis that `T` is well formed
* `p`: the position of a node
* `s`: a step from the node
* `hs`: the hypothesis that `s` is a decision

The result is `dgamma ag Gr ε T p s ∈ [0, 1]` for the library's `dgamma` (variant 1). -/
theorem dgamma_mem_Icc (hT : T.WF) (p : Responsibility.Path T)
    (s : Responsibility.Step p.subtree) (hs : s.isDec = true) :
    Responsibility.dgamma ag Gr ε T p s ∈ Set.Icc (0 : K) 1 := by
  refine ⟨Responsibility.dgammaT_nonneg ag Gr ε (hT.subtree p) s hs, ?_⟩
  have h1 : s.target.WF := (hT.subtree p).subtree (.cons s .here)
  have h2 := Responsibility.gammaT_le_one ag Gr ε h1
  have h3 := Responsibility.gammaT_nonneg ag Gr ε (hT.subtree p)
  unfold Responsibility.dgamma Responsibility.dgammaT
  linarith

end Tree

section Range

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **variant 1, forward: a value in [0, 1]** at every decision node, for every group.  From the
library's `dgammaT_nonneg`, `gammaT_nonneg`, `gammaT_le_one`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `view_GSM`
* `Gr`: the group
* `p`: a position of the view
* `hp`: the hypothesis that the node at `p` is a decision node

The result is `R_f(Gr; p) ∈ [0, 1]` for the measure `lbods K` (variant 1). -/
theorem viewRf_mem_lbods (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) (p : Responsibility.Path (treeView G opened π x₀))
    (hp : p.subtree.isDecision = true) :
    viewRf (Responsibility.lbods K) G opened π x₀ ε Gr p ∈ Set.Icc (0 : K) 1 := by
  exact stepMax_mem_Icc _ p fun s =>
    dgamma_mem_Icc _ Gr ε (treeView_wf G opened π x₀ hG hπ hL) p s (isDec_of_isDecision hp s)

/-- **variant 2, forward: a value in [0, 1]** at every node, for every group.  From the library's
`dmu_nonneg`, `dmu_le_one`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `view_GSM`
* `Gr`: the group
* `p`: a position of the view

The result is `R_f(Gr; p) ∈ [0, 1]` for the measure `quwods (ownerInfos K)` (variant 2). -/
theorem viewRf_mem_quwods (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) (p : Responsibility.Path (treeView G opened π x₀)) :
    viewRf (Responsibility.quwods (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p ∈
      Set.Icc (0 : K) 1 :=
  stepMax_mem_Icc _ p fun s => ⟨Responsibility.dmu_nonneg _ _ Gr ε p s,
    Responsibility.dmu_le_one _ _ Gr ε (treeView_wf G opened π x₀ hG hπ hL) p s⟩

/-- **variant 3, forward: a value in [0, 1]** at every node, for every group.  From the library's
`influence_nonneg`, `influence_le_one`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `view_GSM`
* `Gr`: the group
* `p`: a position of the view

The result is `R_f(Gr; p) ∈ [0, 1]` for the measure `odquws (ownerInfos K)` (variant 3). -/
theorem viewRf_mem_odquws (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) (p : Responsibility.Path (treeView G opened π x₀)) :
    viewRf (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p ∈
      Set.Icc (0 : K) 1 :=
  ⟨Responsibility.influence_nonneg _ _ Gr ε p,
    Responsibility.influence_le_one _ _ Gr ε (treeView_wf G opened π x₀ hG hπ hL) p⟩

/-- **variant 4, forward: a value in [0, 1]** at every node, for every group.  From the library's
`drho_nonneg`, `drho_le_one`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `view_GSM`
* `Gr`: the group
* `p`: a position of the view

The result is `R_f(Gr; p) ∈ [0, 1]` for the measure `odquwns (ownerInfos K)` (variant 4). -/
theorem viewRf_mem_odquwns (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) (p : Responsibility.Path (treeView G opened π x₀)) :
    viewRf (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p ∈
      Set.Icc (0 : K) 1 :=
  stepMax_mem_Icc _ p fun s => ⟨Responsibility.drho_nonneg _ _ Gr ε p s,
    Responsibility.drho_le_one _ _ Gr ε (treeView_wf G opened π x₀ hG hπ hL) p s⟩

/-- **variant 0, backward: a value in [0, 1]** (it is 0 or 1 by its definition), without
hypotheses on the model.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`: as in `view_GSM`
* `Gr`: the group
* `q`: a position of the view

The result is `R_b(Gr; q) ∈ [0, 1]` for the measure `clbodm K` (variant 0). -/
theorem viewRb_mem_clbodm (Gr : Responsibility.Group S.M)
    (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr q ∈ Set.Icc (0 : K) 1 := by
  show Responsibility.Rb_clbodm _ _ _ _ _ ∈ _
  unfold Responsibility.Rb_clbodm
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **variant 1, backward: not negative**.  From the library's `pathSum_nonneg`,
`dgammaT_nonneg`.  No upper bound 1 is claimed: backward responsibility is a sum over the
decisions of the group on the play.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `view_GSM`
* `Gr`: the group
* `q`: a position of the view

The result is `0 ≤ R_b(Gr; q)` for the measure `lbods K` (variant 1). -/
theorem viewRb_nonneg_lbods (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) (q : Responsibility.Path (treeView G opened π x₀)) :
    0 ≤ viewRb (Responsibility.lbods K) G opened π x₀ ε Gr q :=
  Responsibility.pathSum_nonneg _ Gr _ (fun p s hp =>
    (dgamma_mem_Icc _ Gr ε (treeView_wf G opened π x₀ hG hπ hL) p s
      (Responsibility.Step.isDec_of_isGdec hp s)).1) q

/-- **variants 2, 3 and 4, backward: not negative**, without hypotheses on the model.  From the
library's `pathSum_nonneg` with `dmu_nonneg`, `rho_nonneg`, `drho_nonneg`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`: as in `view_GSM`
* `Gr`: the group
* `q`: a position of the view

The result is `0 ≤ R_b(Gr; q)` for each of the measures `quwods (ownerInfos K)` (variant 2),
`odquws (ownerInfos K)` (variant 3) and `odquwns (ownerInfos K)` (variant 4). -/
theorem viewRb_nonneg_minimax (Gr : Responsibility.Group S.M)
    (q : Responsibility.Path (treeView G opened π x₀)) :
    0 ≤ viewRb (Responsibility.quwods (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q ∧
      0 ≤ viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q ∧
      0 ≤ viewRb (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q :=
  ⟨Responsibility.pathSum_nonneg _ Gr _ (fun p s _ => Responsibility.dmu_nonneg _ _ Gr ε p s) q,
    Responsibility.pathSum_nonneg _ Gr _ (fun p s _ => Responsibility.rho_nonneg _ _ Gr ε p s) q,
    Responsibility.pathSum_nonneg _ Gr _ (fun p s _ => Responsibility.drho_nonneg _ _ Gr ε p s) q⟩

end Range

end SafeAgents.Resp
