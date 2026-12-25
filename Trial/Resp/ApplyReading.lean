import Trial.Resp.ApplyReach

/-!
# Trial: the variants 1 and 3 read in the closed model (task 4.2)

The definitions of the library read likelihoods from the nodes of a tree.  On the tree view of a
well-formed model they are conditional probabilities of the closed model (`condLike`):

* `isLeast_gamma_treeView`: the guaranteed likelihood `γ` at a node (variant 1) is the least
  conditional probability of the outcome set given the node, over the pure profiles of the opened
  movers and the resolutions of ambiguity under which the node is possible;
* `viewRf_odquws_isGreatest`: the forward responsibility of variant 3 (influence) at a decision
  node is the greatest difference of two such conditional probabilities, given one node that the
  mover cannot tell from it, when only the choices of the group change.

The backward and forward responsibility of variant 1 are built from `γ` (`Rb_lbods`, `Rf_lbods`,
`dgamma_eq`), so the first statement reads both.  The claims name their measure; no main measure
is chosen (question C4).
-/

namespace SafeAgents.Resp

section Reading

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **the guaranteed likelihood of variant 1 in the closed model**: `γ` at a node is the least
conditional probability of the outcome set given the node.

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
* `Gr`: the group (it does not matter for `γ`)
* `q`: the position of a node of the view
* `P`, `[DecidablePred P]`, `hm`: an event, its decision and the hypothesis that it marks the
  node, for example the histories that begin with its partial history (`nodeProb_treeView`)

The result is that `gamma … q` is the least element of the set of the values `condLike … κ ε P ρ`
for the pure profiles `κ` of the opened movers and the resolutions `ρ` of ambiguity per history
under which `P` has a probability that is not 0. -/
theorem isLeast_gamma_treeView (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (q : Responsibility.Path (treeView G opened π x₀)) (P : List (Move S X) → Prop)
    [DecidablePred P] (hm : Marks P q) :
    IsLeast {v : K | ∃ (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀)))
        (ρ : HistRes S X),
        closedLike G opened π (occLabels G opened x₀) κ P ρ (G.rank x₀) [] x₀ ≠ 0 ∧
          v = condLike G opened π x₀ κ ε P ρ}
      (Responsibility.gamma (treeOwner S (occLabels G opened x₀)) Gr ε
        (treeView G opened π x₀) q) := by
  unfold Responsibility.gamma
  rw [Responsibility.gammaT_eq_full]
  constructor
  · obtain ⟨κ, h1⟩ := Responsibility.exists_pmin_eq fun c : Responsibility.Profile _ =>
      Responsibility.rmin q.subtree fun r =>
        Responsibility.like (treeOwner S (occLabels G opened x₀)) ∅ ε c c q.subtree r
    obtain ⟨r, h2⟩ := Responsibility.exists_rmin_eq fun r =>
      Responsibility.like (treeOwner S (occLabels G opened x₀)) ∅ ε κ κ q.subtree r
    obtain ⟨M, ρ, hr, hne, -, hbel⟩ := exists_closedLike_ne_zero G opened π x₀ hG hπ hL q P hm r
    refine ⟨M κ, ρ, hne κ, ?_⟩
    rw [h1, h2, ← likeAt_eq_condLike G opened π x₀ hG hπ ∅ (M κ) ρ q ε P hm (hne κ)]
    refine Eq.trans ?_ (congrArg (fun r' => Responsibility.like
      (treeOwner S (occLabels G opened x₀)) ∅ ε (M κ) (M κ) q.subtree r') hr).symm
    refine (like_congr_labels _ _ _ _ _ _ _ _ _ fun p l hl => ?_).symm
    simp only [ite_self]
    exact hbel κ p l hl
  · rintro _ ⟨κ, ρ, h0, rfl⟩
    rw [← likeAt_eq_condLike G opened π x₀ hG hπ ∅ κ ρ q ε P hm h0]
    exact (Responsibility.pmin_le _ κ).trans (Responsibility.rmin_le _ _)

/-- **the forward responsibility of variant 3 in the closed model** (influence): at a decision
node with the label `l` it is the greatest difference of two conditional probabilities of the
outcome set, given one and the same node with the label `l`, that a change of the group's choices
makes.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`: as in
  `isLeast_gamma_treeView`
* `Gr`: the group
* `p`: a position of the view
* `l`, `hl`: a label and the hypothesis that the node at `p` is a decision node with it

The result is that `R_f(Gr; p)` for the measure `odquws (ownerInfos K)` (variant 3) is the
greatest element of the set of the differences `condLike … κ ε s ρ - condLike … κ' ε s ρ`, where
the partial history `s` marks a node with the label `l`, the pure profiles `κ` and `κ'` of the
opened movers agree at the labels that the group does not own, and `s` has a probability that is
not 0 under `κ`, `ρ` and under `κ'`, `ρ`. -/
theorem viewRf_odquws_isGreatest (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (Gr : Responsibility.Group S.M)
    (p : Responsibility.Path (treeView G opened π x₀))
    (l : (treeSig S (occLabels G opened x₀)).Y) (hl : p.subtree.label? = some l) :
    IsGreatest {v : K | ∃ (s : PartHist S X) (q : Responsibility.Path (treeView G opened π x₀))
        (κ κ' : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X),
        q.subtree.label? = some l ∧ Marks s.IsPrefix q ∧
          (∀ l', treeOwner S (occLabels G opened x₀) l' ∉ Gr → κ l' = κ' l') ∧
          closedLike G opened π (occLabels G opened x₀) κ s.IsPrefix ρ (G.rank x₀) [] x₀ ≠ 0 ∧
          closedLike G opened π (occLabels G opened x₀) κ' s.IsPrefix ρ (G.rank x₀) [] x₀ ≠ 0 ∧
          v = condLike G opened π x₀ κ ε s.IsPrefix ρ - condLike G opened π x₀ κ' ε s.IsPrefix ρ}
      (viewRf (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr p) := by
  show IsGreatest _ (Responsibility.influence Responsibility.ownerInfo
    (treeOwner S (occLabels G opened x₀)) Gr ε (treeView G opened π x₀) p)
  unfold Responsibility.influence
  constructor
  · -- the greatest value is attained
    obtain ⟨τ, h1⟩ := Responsibility.exists_pmax_eq fun τ : Responsibility.Profile _ =>
      Responsibility.rmax (treeView G opened π x₀) fun r =>
        Responsibility.cmax Responsibility.ownerInfo (treeOwner S (occLabels G opened x₀)) Gr
          (treeView G opened π x₀) p fun q =>
            (Responsibility.pmax fun σ => Responsibility.likeAt
              (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀) r q) -
            (Responsibility.pmin fun σ => Responsibility.likeAt
              (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀) r q)
    rw [h1]
    obtain ⟨r, h2⟩ := Responsibility.exists_rmax_eq fun r =>
        Responsibility.cmax Responsibility.ownerInfo (treeOwner S (occLabels G opened x₀)) Gr
          (treeView G opened π x₀) p fun q =>
            (Responsibility.pmax fun σ => Responsibility.likeAt
              (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀) r q) -
            (Responsibility.pmin fun σ => Responsibility.likeAt
              (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀) r q)
    rw [h2]
    obtain ⟨q, hq, h3⟩ := Responsibility.exists_cmax_eq Responsibility.ownerInfo
      (treeOwner S (occLabels G opened x₀)) Gr p fun q =>
            (Responsibility.pmax fun σ => Responsibility.likeAt
              (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀) r q) -
            (Responsibility.pmin fun σ => Responsibility.likeAt
              (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀) r q)
    rw [h3]
    obtain ⟨σM, h4⟩ := Responsibility.exists_pmax_eq fun σ => Responsibility.likeAt
      (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀) r q
    obtain ⟨σm, h5⟩ := Responsibility.exists_pmin_eq fun σ => Responsibility.likeAt
      (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀) r q
    rw [h4, h5]
    obtain ⟨s, hm, -, -⟩ := nodeProb_treeView G opened π hG hπ x₀ q
    obtain ⟨M, ρ, hr, hne, hcg, hbel⟩ :=
      exists_closedLike_ne_zero G opened π x₀ hG hπ hL q s.IsPrefix hm (r.restrict q)
    have key : ∀ σ : Responsibility.Profile (treeSig S (occLabels G opened x₀)),
        Responsibility.likeAt (treeOwner S (occLabels G opened x₀)) Gr ε σ τ
          (treeView G opened π x₀) r q =
        condLike G opened π x₀
          (M fun l' => if treeOwner S (occLabels G opened x₀) l' ∈ Gr then σ l' else τ l') ε
          s.IsPrefix ρ := by
      intro σ
      rw [← likeAt_eq_condLike G opened π x₀ hG hπ Gr _ ρ q ε s.IsPrefix hm (hne _)]
      refine Eq.trans ?_ (congrArg (fun r' => Responsibility.like
        (treeOwner S (occLabels G opened x₀)) Gr ε _ _ q.subtree r') hr).symm
      refine like_congr_labels _ _ _ _ _ _ _ _ _ fun p' l' hl' => ?_
      simp only [ite_self]
      exact (hbel (fun l' => if treeOwner S (occLabels G opened x₀) l' ∈ Gr then σ l' else τ l')
        p' l' hl').symm
    refine ⟨s, q, _, _, ρ, (Responsibility.ownerInfo_mem_cls _ Gr hl q).1 hq, hm,
      fun l' hl' => hcg _ _ l' ?_, hne _, hne _, congrArg₂ (· - ·) (key σM) (key σm)⟩
    rw [ite_eq_right hl', ite_eq_right hl']
  · -- no difference is greater
    rintro _ ⟨s, q, κ, κ', ρ, hq, hm, hag, h0, h0', rfl⟩
    rw [← likeAt_eq_condLike G opened π x₀ hG hπ Gr κ ρ q ε s.IsPrefix hm h0,
      ← likeAt_eq_condLike G opened π x₀ hG hπ Gr κ' ρ q ε s.IsPrefix hm h0']
    have h6 : Responsibility.likeAt (treeOwner S (occLabels G opened x₀)) Gr ε κ' κ'
        (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q =
        Responsibility.likeAt (treeOwner S (occLabels G opened x₀)) Gr ε κ' κ
        (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q := by
      refine like_congr_labels _ _ _ _ _ _ _ _ _ fun p' l' _ => ?_
      by_cases hl' : treeOwner S (occLabels G opened x₀) l' ∈ Gr
      · simp only [hl', ite_true]
      · simp only [hl', ite_false]
        exact (hag l' hl').symm
    rw [h6]
    refine (sub_le_sub (Responsibility.le_pmax (fun σ => Responsibility.likeAt
        (treeOwner S (occLabels G opened x₀)) Gr ε σ κ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q) κ)
      (Responsibility.pmin_le (fun σ => Responsibility.likeAt
        (treeOwner S (occLabels G opened x₀)) Gr ε σ κ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q) κ')).trans ?_
    refine le_trans ?_ (Responsibility.le_pmax _ κ)
    refine le_trans ?_ (Responsibility.le_rmax _
      (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀))
    exact Responsibility.le_cmax Responsibility.ownerInfo _ Gr p _
      ((Responsibility.ownerInfo_mem_cls _ Gr hl q).2 hq)

end Reading

end SafeAgents.Resp
