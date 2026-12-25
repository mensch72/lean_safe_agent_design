import Trial.Resp.ApplyPlay

/-!
# Trial: responsibility that a group can avoid, on unfolded models (task 4.2)

The library's axiom (NUR), "no unavoidable responsibility", says that every group has a strategy
all of whose possible outcomes carry no backward responsibility.  The library proves it for the
variants 2 and 4 (`quwods_NUR`, `odquwns_NUR`).  Here it is read in the closed model:

* `like_eq_zero_of_follows`: in any tree, an event that contains no outcome at a leaf whose way
  follows the group's strategy has the likelihood 0;
* `view_NUR`: for a measure with (NUR) the group has a pure profile, one action for each of its
  labels, under which the plays for which it bears backward responsibility have probability 0 in
  the closed model, whatever the other opened movers do and however ambiguity is resolved;
* `avoidable_quwods`, `avoidable_odquwns`: the instances for the variants 2 and 4.

An action is chosen per label, that is, per event type and information state, so the profile is
one that the movers can follow.  The library shows (NUR) to fail for the variants 0, 1 and 3 (over
ℚ, `clbodm_not_NUR`, `lbods_not_NUR`, `odquws_not_NUR`); nothing is claimed for them here.
-/

namespace SafeAgents.Resp

section Tree

variable {K : Type} [Field K] {Sg : Responsibility.Sig} {O I : Type} [DecidableEq I]
  (ag : Responsibility.OwnerMap Sg I) (Gr : Responsibility.Group I) (ε : O → Prop)
  [DecidablePred ε] (σ τ : Responsibility.Profile Sg)

/-- **an event that the group's strategy excludes has the likelihood 0**: if no leaf whose way
follows `σ` at the nodes of the group has its outcome in `ε`, then `ε` has the likelihood 0 under
`σ`, whatever the others do and however ambiguity is resolved.

* `K`, `[Field K]`, `Sg`, `O`, `I`, `[DecidableEq I]`: the scalars, the signature, the outcomes
  and the agents
* `ag`, `Gr`: the owner map and the group
* `ε`, `[DecidablePred ε]`: the event and its decision
* `σ`, `τ`: the profiles of the group and of the others
* `t`: the tree
* `r`: a resolution of the ambiguity of the tree

With the hypothesis that `ε` contains no outcome of a leaf whose way follows `σ` (the last
unnamed argument), the result is `like ag Gr ε σ τ t r = 0`. -/
theorem like_eq_zero_of_follows : ∀ (t : Responsibility.GTree Sg O K) (r : Responsibility.Res t),
    (∀ (q : Responsibility.Path t) (o : O), q.outcome? = some o → q.follows ag Gr σ = true →
      ¬ ε o) → Responsibility.like ag Gr ε σ τ t r = 0
  | .outcome o, _, h => ite_eq_right (h .here o rfl rfl)
  | .decision y child, r, h => by
      refine like_eq_zero_of_follows (child _) (r _) fun q o hq hf =>
        h (.cons (.dec (if ag y ∈ Gr then σ y else τ y)) q) o hq ?_
      have h1 : (!decide (ag y ∈ Gr) ||
          decide ((if ag y ∈ Gr then σ y else τ y) = σ y)) = true := by
        by_cases hy : ag y ∈ Gr <;> simp [hy]
      exact Bool.and_eq_true_iff.2 ⟨h1, hf⟩
  | .ambiguity ι child, (i, r), h =>
      like_eq_zero_of_follows (child i) (r i) fun q o hq hf => h (.cons (.amb i) q) o hq hf
  | .chance ι p child, r, h => by
      have hi : ∀ i, Responsibility.like ag Gr ε σ τ (child i) (r i) = 0 := fun i =>
        like_eq_zero_of_follows (child i) (r i) fun q o hq hf => h (.cons (.chn i) q) o hq hf
      simp only [Responsibility.like, hi, mul_zero, List.map_const', List.sum_replicate,
        smul_zero]

end Tree

section View

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X] {R : Responsibility.RF K}
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **the plays for which a group bears backward responsibility** under a measure: the histories
at the leaves of the view with a backward responsibility of the group that is not 0.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq K]`, `[DecidableEq X]`: the equality tests of the view
* `R`: the measure
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`, `[DecidablePred ε]`: the outcome set and its decision
* `Gr`: the group

The result is a set of histories. -/
def blamedPlays (R : Responsibility.RF K) (Gr : Responsibility.Group S.M) :
    List (Move S X) → Prop :=
  fun H => ∃ q : Responsibility.Path (treeView G opened π x₀),
    q.outcome? = some H ∧ viewRb R G opened π x₀ ε Gr q ≠ 0

open Classical in
/-- **a group can avoid backward responsibility**, for a measure with the library's axiom (NUR):
it has a pure profile under which, in the closed model, the plays for which it bears backward
responsibility have probability 0, whatever the other opened movers do and however ambiguity is
resolved.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `R`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as
  in `view_GSM`
* `hR`: the hypothesis that `R` has (NUR)
* `Gr`: the group

The result is a pure profile `σ`, an action for every label, such that for every profile `τ` of
the others and every resolution `ρ` of ambiguity per history
`closedLike … κ (blamedPlays … R Gr) ρ (rank x₀) [] x₀ = 0` for the profile `κ` in force: `σ` on
the labels owned by the group, `τ` on the others. -/
theorem view_NUR (hR : R.NUR) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M) :
    ∃ σ : Responsibility.Profile (treeSig S (occLabels G opened x₀)),
      ∀ (τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X),
        closedLike G opened π (occLabels G opened x₀)
          (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l)
          (blamedPlays G opened π x₀ ε R Gr) ρ (G.rank x₀) [] x₀ = 0 := by
  obtain ⟨σ, hσ⟩ := hR _ (treeOwner S (occLabels G opened x₀)) _
    (treeView_wf G opened π x₀ hG hπ hL) ε Gr
  refine ⟨σ, fun τ ρ => ?_⟩
  rw [← like_treeView G opened π _ hG hπ x₀ Gr σ τ ρ]
  refine like_eq_zero_of_follows _ Gr _ σ τ _ _ fun q H hq hf => ?_
  rintro ⟨q', hq', hne⟩
  obtain rfl := leaf_unique G opened π x₀ hG hπ q q' hq hq'
  refine hne (hσ q ?_ hf)
  revert hq
  unfold Responsibility.Path.outcome?
  cases q.subtree <;> simp [Responsibility.GTree.isOutcome]

open Classical in
/-- **variant 2: a group can avoid backward responsibility.**  The instance of `view_NUR` for the
library's `quwods_NUR`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `Gr`: as
  in `view_NUR`

The result is that of `view_NUR` for the measure `quwods (ownerInfos K)` (variant 2, the caused
increase in minimax likelihood). -/
theorem avoidable_quwods (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) :
    ∃ σ : Responsibility.Profile (treeSig S (occLabels G opened x₀)),
      ∀ (τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X),
        closedLike G opened π (occLabels G opened x₀)
          (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l)
          (blamedPlays G opened π x₀ ε (Responsibility.quwods (Responsibility.ownerInfos K)) Gr)
          ρ (G.rank x₀) [] x₀ = 0 :=
  view_NUR G opened π x₀ ε Responsibility.quwods_NUR hG hπ hL Gr

open Classical in
/-- **variant 4: a group can avoid backward responsibility.**  The instance of `view_NUR` for the
library's `odquwns_NUR`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `Gr`: as
  in `view_NUR`

The result is that of `view_NUR` for the measure `odquwns (ownerInfos K)` (variant 4,
negligence). -/
theorem avoidable_odquwns (hG : G.WF) (hπ : π.IsPolicy) (hL : G.NoAbsentMindedness opened x₀)
    (Gr : Responsibility.Group S.M) :
    ∃ σ : Responsibility.Profile (treeSig S (occLabels G opened x₀)),
      ∀ (τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X),
        closedLike G opened π (occLabels G opened x₀)
          (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l)
          (blamedPlays G opened π x₀ ε (Responsibility.odquwns (Responsibility.ownerInfos K)) Gr)
          ρ (G.rank x₀) [] x₀ = 0 :=
  view_NUR G opened π x₀ ε Responsibility.odquwns_NUR hG hπ hL Gr

end View

end SafeAgents.Resp
