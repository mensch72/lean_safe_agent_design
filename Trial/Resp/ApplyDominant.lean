import Trial.Resp.ApplySafe
import Trial.Resp.ApplyReading
import Trial.Resp.ApplyRecall
import Responsibility.Results.OrbitA5
import Responsibility.Results.Sweep12L

/-!
# Trial: no responsibility along a dominant plan, on unfolded models (task 4.2)

The library's property `DomZero` says: under complete information of a group, the group bears no
backward responsibility at an outcome of its plan if at each of its decisions on the way the
action of the plan does not raise the least likelihood of the event that the group can attain,
whatever the others do and however ambiguity is resolved.  The library proves it for the variants
3 and 4 (`odquws_DomZero`, `odquwns_DomZero`).  Here all hypotheses are stated in the model:

* complete information at the draws (`CompleteInformationAtDraws`), which gives the library's
  hypothesis by `label_unique_of_completeInformation`;
* `DominantAlong`: the plan is dominant along a play, in conditional probabilities of the closed
  model; `domAt_of_dominantAlong` derives the library's `DomAt`;
* the play is possible when the group follows the plan (`follows_of_closedLike`).

`noBlame_of_dominant_odquws` and `noBlame_of_dominant_odquwns` are the results.  The library module
closes over 138 modules of the library, so this file is apart from the others.
-/

namespace SafeAgents.Resp

section Dominant

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)

/-- **the plan `σ` of the group is dominant along the play `H`**: at every decision move `m` of a
member in `H`, after the moves `k`, and for every way to play from the draw of `m` on, the group
can take the action of `σ` at the label of `m`, change its later choices, and make the outcome set
no more probable, given the draw, with the same play of the others and the same resolution of
ambiguity.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`, `[DecidablePred ε]`: the outcome set (the bad outcomes) and its decision
* `Gr`: the group
* `σ`: the plan, an action for every label (only the labels of the group are read)
* `H`: the play

The result is the proposition: for every beginning `k ++ [m]` of `H` with a decision move `m` of a
member, every label `l` of the view that is the label of `m`, and every pure profile `κ` and
resolution `ρ` under which the partial history `s = PartHist.drawn k m.e m.y` has a probability
that is not 0, there is a pure profile `κ'` that agrees with `κ` at the labels that the group does
not own, takes the action `σ l` at `l`, gives `s` a probability that is not 0, and has
`condLike … κ' ε s ρ ≤ condLike … κ ε s ρ`. -/
def DominantAlong (ε : List (Move S X) → Prop) [DecidablePred ε] (Gr : Responsibility.Group S.M)
    (σ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (H : List (Move S X)) :
    Prop :=
  ∀ (k : List (Move S X)) (m : Move S X), k ++ [m] <+: H → G.isDecision opened m.e m.y = true →
    S.owner m.e ∈ Gr → ∀ l : (treeSig S (occLabels G opened x₀)).Y, G.labelOf m = l.1 →
      ∀ (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X),
        closedLike G opened π (occLabels G opened x₀) κ (PartHist.drawn k m.e m.y).IsPrefix ρ
            (G.rank x₀) [] x₀ ≠ 0 →
          ∃ κ' : Responsibility.Profile (treeSig S (occLabels G opened x₀)),
            (∀ l', treeOwner S (occLabels G opened x₀) l' ∉ Gr → κ' l' = κ l') ∧ κ' l = σ l ∧
              closedLike G opened π (occLabels G opened x₀) κ'
                (PartHist.drawn k m.e m.y).IsPrefix ρ (G.rank x₀) [] x₀ ≠ 0 ∧
              condLike G opened π x₀ κ' ε (PartHist.drawn k m.e m.y).IsPrefix ρ ≤
                condLike G opened π x₀ κ ε (PartHist.drawn k m.e m.y).IsPrefix ρ

/-- a decision node on the way to a play is marked by the draw of a decision move of the play.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`, `G`,
  `opened`, `π`, `x₀`: as in `DominantAlong`
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `q`, `H`, `hq`: a leaf of the view, its history and the hypothesis `q.outcome? = some H`
* `x`, `hx`: a node on the way to `q` with the step taken there, from the library's `q.prefixes`
* `l`, `hl`: a label and the hypothesis that the node is a decision node with it

The result is a beginning `k ++ [m]` of `H` such that `m` is a decision move of an opened mover
with the label `l` and `PartHist.drawn k m.e m.y` marks the node. -/
theorem exists_draw_of_decision (hG : G.WF) (hπ : π.IsPolicy)
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H)
    (x : Σ q : Responsibility.Path (treeView G opened π x₀), Responsibility.Step q.subtree)
    (hx : x ∈ q.prefixes) {l : (treeSig S (occLabels G opened x₀)).Y}
    (hl : x.1.subtree.label? = some l) :
    ∃ (k : List (Move S X)) (m : Move S X), k ++ [m] <+: H ∧
      G.isDecision opened m.e m.y = true ∧ G.labelOf m = l.1 ∧
        Marks (PartHist.drawn k m.e m.y).IsPrefix x.1 := by
  obtain ⟨p, hp⟩ := exists_append_of_mem_prefixes q x hx
  obtain ⟨s, hm, hs, -⟩ := nodeProb_treeView G opened π hG hπ x₀ x.1
  obtain ⟨k, e, y, rfl, hd, hle⟩ := hs l hl
  have ho : (Responsibility.Path.cons x.2 p).outcome? = some H := by
    rw [← outcome_append x.1, ← hp, hq]
  obtain ⟨m, hpre, rfl, rfl⟩ := hm.1 _ H ho
  exact ⟨k, m, hpre, hd, hle, hm⟩

/-- a play that is possible when the group plays `σ` follows `σ` in the tree view.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`, `G`,
  `opened`, `π`, `x₀`: as in `DominantAlong`
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `Gr`: the group
* `σ`, `τ`: the pure profiles of the group and of the others
* `ρ`: a resolution of ambiguity per history
* `q`, `H`, `hq`: a leaf of the view, its history and the hypothesis `q.outcome? = some H`
* `h0`: the hypothesis that the play `H` has a probability that is not 0 when the group plays `σ`,
  the others play `τ` and ambiguity is resolved by `ρ`

The result is `q.follows … Gr σ = true`: at every decision node of the group on the way to `q` the
action is that of `σ`. -/
theorem follows_of_closedLike (hG : G.WF) (hπ : π.IsPolicy) (Gr : Responsibility.Group S.M)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H)
    (h0 : closedLike G opened π (occLabels G opened x₀)
      (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) (fun H' => H' = H)
      ρ (G.rank x₀) [] x₀ ≠ 0) :
    q.follows (treeOwner S (occLabels G opened x₀)) Gr σ = true := by
  by_contra hf
  refine h0 ?_
  rw [← like_treeView G opened π _ hG hπ x₀ Gr σ τ ρ]
  refine like_eq_zero_of_follows _ Gr _ σ τ _ _ fun q' H' hq' hf' hH' => ?_
  subst hH'
  obtain rfl := leaf_unique G opened π x₀ hG hπ q q' hq hq'
  exact hf hf'

end Dominant

section Results

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **dominance in the model gives the library's condition of domination** along the way to the
play.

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
* `Gr`: the group
* `σ`: the plan of the group
* `q`, `H`, `hq`: a leaf of the view, its history and the hypothesis `q.outcome? = some H`
* `hd`: the hypothesis that `σ` is dominant along `H`

The result is the library's `DomAt` for the tree view, the group, the plan and `q`. -/
theorem domAt_of_dominantAlong (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (σ : Responsibility.Profile (treeSig S (occLabels G opened x₀)))
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H) (hd : DominantAlong G opened π x₀ ε Gr σ H) :
    Responsibility.DomAt (treeOwner S (occLabels G opened x₀)) (treeView G opened π x₀) ε Gr σ
      q := by
  intro x hx l hl hown τ r
  refine le_antisymm ?_ (Responsibility.le_pmin fun σ' => Responsibility.pmin_le _ _)
  obtain ⟨σ₀, hσ₀⟩ := Responsibility.exists_pmin_eq fun σ' => Responsibility.likeAt
    (treeOwner S (occLabels G opened x₀)) Gr ε σ' τ (treeView G opened π x₀) r x.1
  rw [hσ₀]
  obtain ⟨k, m, hpre, hdec, hlm, hm⟩ :=
    exists_draw_of_decision G opened π x₀ hG hπ q hq x hx hl
  have hme : S.owner m.e ∈ Gr := by
    have he : m.e = l.1.1 := congrArg Prod.fst hlm
    rw [he]
    exact hown
  obtain ⟨M, ρ, hr, hne, -, hbel⟩ :=
    exists_closedLike_ne_zero G opened π x₀ hG hπ hL x.1 _ hm (r.restrict x.1)
  -- the likelihood from the node under one profile of all movers
  have key : ∀ κ : Responsibility.Profile (treeSig S (occLabels G opened x₀)),
      closedLike G opened π (occLabels G opened x₀) κ (PartHist.drawn k m.e m.y).IsPrefix ρ
        (G.rank x₀) [] x₀ ≠ 0 →
      condLike G opened π x₀ κ ε (PartHist.drawn k m.e m.y).IsPrefix ρ =
        Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε κ κ x.1.subtree
          (r.restrict x.1) := fun κ h0 =>
    (likeAt_eq_condLike G opened π x₀ hG hπ Gr κ ρ x.1 ε _ hm h0).symm.trans
      (congrArg (fun r' => Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε κ κ
        x.1.subtree r') hr)
  obtain ⟨κ', hoff, hact, h0', hle⟩ := hd k m hpre hdec hme l hlm
    (M fun l' => if treeOwner S (occLabels G opened x₀) l' ∈ Gr then σ₀ l' else τ l') ρ (hne _)
  rw [key _ (hne _), key _ h0'] at hle
  refine (Responsibility.pmin_le _ κ').trans (le_trans (le_of_eq ?_) (hle.trans (le_of_eq ?_)))
  · refine like_congr_labels _ _ _ _ _ _ _ _ _ fun p l' hl' => ?_
    rw [← hact, Function.update_eq_self]
    by_cases ho : treeOwner S (occLabels G opened x₀) l' ∈ Gr
    · simp only [ho, ite_true]
    · simp only [ho, ite_false]
      rw [hoff l' ho, hbel (fun l' => if treeOwner S (occLabels G opened x₀) l' ∈ Gr then σ₀ l'
        else τ l') p l' hl']
      exact (ite_eq_right ho).symm
  · refine like_congr_labels _ _ _ _ _ _ _ _ _ fun p l' hl' => ?_
    simp only [ite_self]
    exact hbel (fun l' => if treeOwner S (occLabels G opened x₀) l' ∈ Gr then σ₀ l' else τ l')
      p l' hl'

/-- **no responsibility along a dominant plan**, for a measure with the library's property
`DomZero`: if the group has complete information at the draws, the play is possible when the group
follows its plan, and the plan is dominant along the play, then the group bears no backward
responsibility for the play.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `Gr`,
  `σ`, `q`, `H`, `hq`, `hd`: as in `domAt_of_dominantAlong`
* `R`: the measure
* `hR`: the hypothesis that `R` has `DomZero`
* `hC`: complete information of the group at the draws
* `τ`, `ρ`, `h0`: a pure profile of the others, a resolution of ambiguity and the hypothesis that
  the play `H` has a probability that is not 0 when the group plays `σ`

The result is `R_b(Gr; H) = 0`. -/
theorem view_DomZero {R : Responsibility.RF K} (hR : R.DomZero) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (hC : CompleteInformationAtDraws G (fun i => decide (i ∈ Gr)) x₀)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H)
    (h0 : closedLike G opened π (occLabels G opened x₀)
      (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) (fun H' => H' = H)
      ρ (G.rank x₀) [] x₀ ≠ 0)
    (hd : DominantAlong G opened π x₀ ε Gr σ H) :
    viewRb R G opened π x₀ ε Gr q = 0 := by
  refine hR _ _ _ (treeView_wf G opened π x₀ hG hπ hL) ε Gr (fun l hl => ?_) σ q ?_
    (follows_of_closedLike G opened π x₀ hG hπ Gr σ τ ρ q hq h0)
    (domAt_of_dominantAlong G opened π x₀ ε hG hπ hL Gr σ q hq hd)
  · exact Responsibility.countLabel_le_one_of_uniq fun p p' hp hp' =>
      label_unique_of_completeInformation G opened π x₀ hG hπ Gr hC l hl p p' hp hp'
  · revert hq
    unfold Responsibility.Path.outcome?
    cases q.subtree <;> simp [Responsibility.GTree.isOutcome]

/-- **variant 3: no responsibility along a dominant plan.**  The instance of `view_DomZero` for
the library's `odquws_DomZero`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `Gr`,
  `hC`, `σ`, `τ`, `ρ`, `q`, `H`, `hq`, `h0`, `hd`: as in `view_DomZero`

The result is `R_b(Gr; H) = 0` for the measure `odquws (ownerInfos K)` (variant 3). -/
theorem noBlame_of_dominant_odquws (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (hC : CompleteInformationAtDraws G (fun i => decide (i ∈ Gr)) x₀)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H)
    (h0 : closedLike G opened π (occLabels G opened x₀)
      (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) (fun H' => H' = H)
      ρ (G.rank x₀) [] x₀ ≠ 0)
    (hd : DominantAlong G opened π x₀ ε Gr σ H) :
    viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q = 0 :=
  view_DomZero G opened π x₀ ε Responsibility.odquws_DomZero hG hπ hL Gr hC σ τ ρ q hq h0 hd

/-- **variant 4: no responsibility along a dominant plan.**  The instance of `view_DomZero` for
the library's `odquwns_DomZero`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `Gr`,
  `hC`, `σ`, `τ`, `ρ`, `q`, `H`, `hq`, `h0`, `hd`: as in `view_DomZero`

The result is `R_b(Gr; H) = 0` for the measure `odquwns (ownerInfos K)` (variant 4). -/
theorem noBlame_of_dominant_odquwns (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (hC : CompleteInformationAtDraws G (fun i => decide (i ∈ Gr)) x₀)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H)
    (h0 : closedLike G opened π (occLabels G opened x₀)
      (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) (fun H' => H' = H)
      ρ (G.rank x₀) [] x₀ ≠ 0)
    (hd : DominantAlong G opened π x₀ ε Gr σ H) :
    viewRb (Responsibility.odquwns (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q = 0 :=
  view_DomZero G opened π x₀ ε Responsibility.odquwns_DomZero hG hπ hL Gr hC σ τ ρ q hq h0 hd

end Results

end SafeAgents.Resp
