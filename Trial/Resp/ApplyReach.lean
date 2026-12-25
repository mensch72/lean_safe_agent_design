import Trial.Resp.ApplyPlay
import Trial.Resp.UnfoldAttain
import Trial.Resp.UnfoldAt

/-!
# Trial: every node of the tree view can be reached without changing the play after it (task 4.2)

The value functions of the library (`gamma`, `lam`, `rho`, `influence`) read likelihoods from a
node under profiles and resolutions of the whole tree, also under those that do not reach the
node.  A conditional probability of the closed model needs a profile and a resolution that reach
it.  This file closes the gap:

* `exists_reaching`: in a well-formed tree without a branch of probability zero, every node is
  reached with a probability that is not 0 after a change of the profile at the labels above the
  node only, and of the resolution off the node only;
* `like_congr_labels`: a likelihood reads the profiles at the labels that occur only;
* `condLike`: the conditional probability in the closed model; `likeAt_eq_condLike`: it is the
  likelihood from a node that is reached; `exists_closedLike_ne_zero`: every node of the view is
  reached in the closed model after such a change.
-/

namespace SafeAgents.Resp

section Tree

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Sg : Responsibility.Sig}
  {O : Type}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the probability of reaching a node does not read the profile at a label that does not occur.

* `K`, `[Field K]`, `Sg`, `O`: the scalars, their arithmetic, the signature and the outcomes
* `y`, `a`: a label and an action for it
* `κ`: a pure profile
* `t`: the tree
* `r`: a resolution of the ambiguity of the tree
* `q`: a position in the tree

With the hypothesis that no node of `t` has the label `y` (the last unnamed argument), the
result is `nodeProb (κ with a at y) r q = nodeProb κ r q`. -/
theorem nodeProb_update {y : Sg.Y} (a : Sg.Act y) (κ : Responsibility.Profile Sg) :
    ∀ {t : Responsibility.GTree Sg O K} (r : Responsibility.Res t) (q : Responsibility.Path t),
      (∀ p : Responsibility.Path t, p.subtree.label? ≠ some y) →
        nodeProb (Function.update κ y a) r q = nodeProb κ r q
  | t, r, .here, _ => by cases t <;> rfl
  | .decision z child, r, .cons (.dec b) q, h => by
      have hz : z ≠ y := fun hzy => h .here (congrArg some hzy)
      simp only [nodeProb, Function.update_of_ne hz]
      rw [nodeProb_update a κ (r b) q fun p => h (.cons (.dec b) p)]
  | .ambiguity ι child, (i, r), .cons (.amb j) q, h => by
      simp only [nodeProb]
      rw [nodeProb_update a κ (r j) q fun p => h (.cons (.amb j) p)]
  | .chance ι w child, r, .cons (.chn j) q, h => by
      simp only [nodeProb]
      rw [nodeProb_update a κ (r j) q fun p => h (.cons (.chn j) p)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- a likelihood reads the profiles at the labels that occur in the tree only.

* `K`, `[Field K]`, `Sg`, `O`: the scalars, their arithmetic, the signature and the outcomes
* `I`, `[DecidableEq I]`, `ag`, `Gr`: the agents, their equality test, the owner map, the group
* `ε`, `[DecidablePred ε]`: the event and its decision
* `σ`, `τ`, `σ'`, `τ'`: two pairs of profiles of the group and of the others
* `t`: the tree
* `r`: a resolution of the ambiguity of the tree

With the hypothesis that the two profiles in force (`σ` or `σ'` on the labels owned by the group,
`τ` or `τ'` on the others) agree at every label that occurs in `t` (the last unnamed argument),
the result is `like ag Gr ε σ τ t r = like ag Gr ε σ' τ' t r`. -/
theorem like_congr_labels {I : Type} [DecidableEq I] (ag : Responsibility.OwnerMap Sg I)
    (Gr : Responsibility.Group I) (ε : O → Prop) [DecidablePred ε]
    (σ τ σ' τ' : Responsibility.Profile Sg) :
    ∀ (t : Responsibility.GTree Sg O K) (r : Responsibility.Res t),
      (∀ (p : Responsibility.Path t) (y : Sg.Y), p.subtree.label? = some y →
        (if ag y ∈ Gr then σ y else τ y) = if ag y ∈ Gr then σ' y else τ' y) →
      Responsibility.like ag Gr ε σ τ t r = Responsibility.like ag Gr ε σ' τ' t r
  | .outcome _, _, _ => rfl
  | .decision y child, r, h => by
      simp only [Responsibility.like]
      rw [h .here y rfl]
      exact like_congr_labels ag Gr ε σ τ σ' τ' (child _) (r _) fun p z hz =>
        h (.cons (.dec (if ag y ∈ Gr then σ' y else τ' y)) p) z hz
  | .ambiguity ι child, (i, r), h =>
      like_congr_labels ag Gr ε σ τ σ' τ' (child i) (r i) fun p z hz => h (.cons (.amb i) p) z hz
  | .chance ι w child, r, h => by
      simp only [Responsibility.like]
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      rw [like_congr_labels ag Gr ε σ τ σ' τ' (child i) (r i) fun p z hz =>
        h (.cons (.chn i) p) z hz]

/-- the label of a decision node of a well-formed tree does not occur below it.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `Sg`, `O`: the tree signature and the outcomes
* `y`, `child`: the label and the subtrees of the node
* `h`: the hypothesis that the node is well formed
* `a`: an action
* `p`: a position of the subtree after `a`

The result is `p.subtree.label? ≠ some y`. -/
theorem label_ne_of_wf {y : Sg.Y} {child : Sg.Act y → Responsibility.GTree Sg O K}
    (h : (Responsibility.GTree.decision y child).WF) (a : Sg.Act y)
    (p : Responsibility.Path (child a)) : p.subtree.label? ≠ some y := fun hp => by
  have h1 := Responsibility.countLabel_eq_zero_iff.1 (h.countLabel_child a)
  have h2 := (Responsibility.mem_positionsWithLabel y p).2 hp
  rw [h1] at h2
  exact List.not_mem_nil h2

/-- **every node can be reached without changing the play after it**: in a well-formed tree
without a branch of probability zero, for every node and every resolution after it there are a
change `M` of the profiles and a resolution of the whole tree under which the node is reached
with a probability that is not 0.  The change sets the actions on the way to the node; it does
not touch the labels that occur from the node on.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `Sg`, `O`: the tree signature and the outcomes
* `t`: the tree
* `q`: the position of the node
* `r₀`: a resolution of the ambiguity from the node on

With the hypotheses `t.WF` and `posB t = true` (the unnamed arguments), the result is a map `M` of
profiles and a resolution `r'` of `t` such that `r'` is `r₀` from the node on, the node is reached
with a probability that is not 0 under `M κ` and `r'` for every `κ`, `M κ` and `M κ'` agree where
`κ` and `κ'` agree, and `M κ` is `κ` at every label that occurs from the node on. -/
theorem exists_reaching : ∀ {t : Responsibility.GTree Sg O K} (q : Responsibility.Path t),
    t.WF → posB t = true → ∀ r₀ : Responsibility.Res q.subtree,
      ∃ (M : Responsibility.Profile Sg → Responsibility.Profile Sg) (r' : Responsibility.Res t),
        r'.restrict q = r₀ ∧ (∀ κ, nodeProb (M κ) r' q ≠ 0) ∧
          (∀ κ κ' y, κ y = κ' y → M κ y = M κ' y) ∧
          ∀ κ (p : Responsibility.Path q.subtree) y, p.subtree.label? = some y → M κ y = κ y
  | t, .here, _, _, r₀ => by
      refine ⟨id, r₀, ?_, fun κ => ?_, fun _ _ _ h => h, fun _ _ _ _ => rfl⟩
      · cases t <;> rfl
      · cases t <;> exact one_ne_zero
  | .decision y child, .cons (.dec a) q, hT, hpos, r₀ => by
      have hpos' : posB (child a) = true :=
        List.all_eq_true.1 hpos a (Responsibility.Ix.mem_elems _ a)
      obtain ⟨M, r₁, hr, hne, hcg, hbel⟩ := exists_reaching q (hT.decision a) hpos' r₀
      have hy : ∀ p : Responsibility.Path (child a), p.subtree.label? ≠ some y :=
        label_ne_of_wf hT a
      obtain ⟨ru, hu⟩ : ∃ ru : (b : Sg.Act y) → Responsibility.Res (child b), ru a = r₁ :=
        ⟨Function.update (fun b => Responsibility.Res.default (child b)) a r₁,
          Function.update_self ..⟩
      refine ⟨fun κ => Function.update (M κ) y a, ru, ?_, fun κ => ?_, fun κ κ' z hz => ?_,
        fun κ p z hz => ?_⟩
      · exact (congrArg (fun r => Responsibility.Res.restrict r q) hu).trans hr
      · have h1 : nodeProb (t := .decision y child) (Function.update (M κ) y a) ru
            (.cons (.dec a) q) = nodeProb (M κ) r₁ q := by
          refine (ite_eq_left (Function.update_self ..)).trans ?_
          rw [hu]
          exact nodeProb_update a (M κ) r₁ q hy
        rw [h1]
        exact hne κ
      · by_cases h : z = y
        · subst h
          simp only [Function.update_self]
        · simp only [Function.update_of_ne h]
          exact hcg κ κ' z hz
      · have hzy : z ≠ y := by
          rintro rfl
          exact hy (q.append p) ((congrArg Responsibility.GTree.label?
            (Responsibility.Path.subtree_append q p)).trans hz)
        simp only [Function.update_of_ne hzy]
        exact hbel κ p z hz
  | .ambiguity ι child, .cons (.amb i) q, hT, hpos, r₀ => by
      have hpos' : posB (child i) = true :=
        List.all_eq_true.1 hpos i (Responsibility.Ix.mem_elems _ i)
      obtain ⟨M, r₁, hr, hne, hcg, hbel⟩ := exists_reaching q (hT.ambiguity i) hpos' r₀
      obtain ⟨ru, hu⟩ : ∃ ru : (b : ι.T) → Responsibility.Res (child b), ru i = r₁ :=
        ⟨Function.update (fun b => Responsibility.Res.default (child b)) i r₁,
          Function.update_self ..⟩
      refine ⟨M, (i, ru), ?_, fun κ => ?_, hcg, hbel⟩
      · exact (congrArg (fun r => Responsibility.Res.restrict r q) hu).trans hr
      · have h1 : nodeProb (t := .ambiguity ι child) (M κ) (i, ru) (.cons (.amb i) q) =
            nodeProb (M κ) r₁ q :=
          (ite_eq_left rfl).trans (congrArg (fun r => nodeProb (M κ) r q) hu)
        rw [h1]
        exact hne κ
  | .chance ι w child, .cons (.chn i) q, hT, hpos, r₀ => by
      have hpos0 := Bool.and_eq_true_iff.1 hpos
      have hw : 0 < w i :=
        of_decide_eq_true (List.all_eq_true.1 hpos0.1 i (Responsibility.Ix.mem_elems _ i))
      have hpos' : posB (child i) = true :=
        List.all_eq_true.1 hpos0.2 i (Responsibility.Ix.mem_elems _ i)
      obtain ⟨M, r₁, hr, hne, hcg, hbel⟩ := exists_reaching q (hT.chance.2.2 i) hpos' r₀
      obtain ⟨ru, hu⟩ : ∃ ru : (b : ι.T) → Responsibility.Res (child b), ru i = r₁ :=
        ⟨Function.update (fun b => Responsibility.Res.default (child b)) i r₁,
          Function.update_self ..⟩
      refine ⟨M, ru, ?_, fun κ => ?_, hcg, hbel⟩
      · exact (congrArg (fun r => Responsibility.Res.restrict r q) hu).trans hr
      · have h1 : nodeProb (t := .chance ι w child) (M κ) ru (.cons (.chn i) q) =
            w i * nodeProb (M κ) r₁ q :=
          congrArg (fun r => w i * nodeProb (M κ) r q) hu
        rw [h1]
        exact mul_ne_zero hw.ne' (hne κ)

end Tree

section View

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)

/-- **The conditional probability in the closed model**: the probability of an outcome set given
an event, when the opened movers play a pure profile, the closed movers their policy, and
ambiguity is resolved per history.
Mathematically `P^{κ,π,ρ}_{x₀}[ε | P] = P[ε ∩ P] / P[P]` (0 if the event has the probability 0).

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `κ`: the pure profile of the opened movers, an action for every label
* `ε`, `[DecidablePred ε]`: the outcome set, a set of histories, and its decision
* `P`, `[DecidablePred P]`: the event that is given, a set of histories, and its decision
* `ρ`: the resolution of ambiguity per history

The result is an element of `K`. -/
def condLike (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀)))
    (ε : List (Move S X) → Prop) [DecidablePred ε] (P : List (Move S X) → Prop)
    [DecidablePred P] (ρ : HistRes S X) : K :=
  closedLike G opened π (occLabels G opened x₀) κ (fun H => ε H ∧ P H) ρ (G.rank x₀) [] x₀ /
    closedLike G opened π (occLabels G opened x₀) κ P ρ (G.rank x₀) [] x₀

/-- the likelihood from a node that is reached is the conditional probability given the node, for
one pure profile of all opened movers.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`, `G`,
  `opened`, `π`, `x₀`: as in `condLike`
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `Gr`: the group (it does not matter, since both profiles are `κ`)
* `κ`: the pure profile of the opened movers
* `ρ`: the resolution of ambiguity per history
* `q`: the position of a node of the view
* `ε`, `P`, `[DecidablePred ε]`, `[DecidablePred P]`: two sets of histories and their decisions
* `hm`: the hypothesis that `P` marks the node
* `h0`: the hypothesis that `P` has a probability that is not 0 under `κ` and `ρ`

The result is `likeAt … Gr ε κ κ (treeRes … ρ) q = condLike … κ ε P ρ`. -/
theorem likeAt_eq_condLike (hG : G.WF) (hπ : π.IsPolicy) (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (q : Responsibility.Path (treeView G opened π x₀)) (ε P : List (Move S X) → Prop)
    [DecidablePred ε] [DecidablePred P] (hm : Marks P q)
    (h0 : closedLike G opened π (occLabels G opened x₀) κ P ρ (G.rank x₀) [] x₀ ≠ 0) :
    Responsibility.likeAt (treeOwner S (occLabels G opened x₀)) Gr ε κ κ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q =
      condLike G opened π x₀ κ ε P ρ := by
  have h := likeAt_treeView_eq_div G opened π hG hπ x₀ Gr κ κ ρ q ε P hm
  simp only [ite_self] at h
  exact h h0

/-- **every node of the view can be reached without changing the play after it**: for every node
and every resolution after it there are a change `M` of the profiles and a resolution `ρ` per
history under which the node has a probability that is not 0 in the closed model.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`, `G`,
  `opened`, `π`, `x₀`, `hG`, `hπ`: as in `likeAt_eq_condLike`
* `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `hL`: the hypothesis that no label of an opened mover recurs on a history from `x₀`
* `q`: the position of a node of the view
* `P`, `[DecidablePred P]`, `hm`: an event, its decision and the hypothesis that it marks the
  node
* `r₀`: a resolution of the ambiguity of the subtree at the node

The result is a map `M` of profiles and a resolution `ρ` per history such that `treeRes … ρ` is
`r₀` from the node on, `P` has a probability that is not 0 under `M κ` and `ρ` for every `κ`, `M κ`
and `M κ'` agree where `κ` and `κ'` agree, and `M κ` is `κ` at every label that occurs from the
node on. -/
theorem exists_closedLike_ne_zero [IsStrictOrderedRing K] (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (q : Responsibility.Path (treeView G opened π x₀))
    (P : List (Move S X) → Prop) [DecidablePred P] (hm : Marks P q)
    (r₀ : Responsibility.Res q.subtree) :
    ∃ (M : Responsibility.Profile (treeSig S (occLabels G opened x₀)) →
        Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X),
      (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀).restrict q = r₀ ∧
        (∀ κ, closedLike G opened π (occLabels G opened x₀) (M κ) P ρ (G.rank x₀) [] x₀ ≠ 0) ∧
        (∀ κ κ' l, κ l = κ' l → M κ l = M κ' l) ∧
        ∀ κ (p : Responsibility.Path q.subtree) l, p.subtree.label? = some l → M κ l = κ l := by
  obtain ⟨M, r', hr, hne, hcg, hbel⟩ := exists_reaching q (treeView_wf G opened π x₀ hG hπ hL)
    (treeView_posProb G opened π x₀ hG hπ) r₀
  obtain ⟨ρ, rfl⟩ := treeRes_surj G opened π _ hG _ [] x₀ r'
  refine ⟨M, ρ, hr, fun κ => ?_, hcg, hbel⟩
  have hocc : ∀ h', G.IsHistory x₀ h' → h'.length ≤ G.rank x₀ →
      ∀ l ∈ G.decisionLabels opened h', l ∈ occLabels G opened x₀ := fun h' hh' hn l hl =>
    (mem_occLabels G opened x₀ l).2 ⟨h', hh', hn, hl⟩
  rw [← nodeProb_eq_closedLike G opened π _ hG hπ _ _ _ hocc q P hm (M κ) ρ]
  exact hne κ

end View

end SafeAgents.Resp
