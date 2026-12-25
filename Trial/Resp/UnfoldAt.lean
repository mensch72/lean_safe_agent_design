import Trial.Resp.UnfoldReach

/-!
# Trial: the likelihood from a node is a conditional probability in the closed model (task 4.1)

The responsibility functions of the library read the likelihood `likeAt … r q` of an event from
the node at a position `q`, under the restriction of a resolution of the whole tree.  For the
tree view of a well-formed model it is the conditional probability of the event in the closed
model, given the partial history of the node:

* `like_and_marks`: in any tree, the likelihood of `ε ∩ P`, for an event `P` that marks the node
  `q`, is the probability of reaching `q` times the likelihood of `ε` from `q`;
* `nodeProb_mul_likeAt_treeView`: the same product in the closed model;
* `likeAt_treeView_eq_div`: the quotient, if the node is reached with a probability that is not 0.
-/

namespace SafeAgents.Resp

section Tree

variable {K : Type} [Field K] {Sg : Responsibility.Sig} {O I : Type} [DecidableEq I]
  (ag : Responsibility.OwnerMap Sg I) (Gr : Responsibility.Group I)
  (σ τ : Responsibility.Profile Sg)

/-- the likelihood reads the event at the outcomes of the tree only.

* `K`, `[Field K]`, `Sg`, `O`, `I`, `[DecidableEq I]`: the scalars, the signature, the outcomes
  and the agents
* `ag`, `Gr`, `σ`, `τ`: as in the library's `like`
* `ε`, `ε'`, `[DecidablePred ε]`, `[DecidablePred ε']`: two events and their decisions
* `t`: the tree
* `r`: a resolution of the ambiguity of the tree

For a tree `t`, a resolution `r` and the hypothesis that `ε` and `ε'` agree at every outcome of
`t` (the unnamed arguments), the result is `like ag Gr ε σ τ t r = like ag Gr ε' σ τ t r`. -/
theorem like_congr_leaves {ε ε' : O → Prop} [DecidablePred ε] [DecidablePred ε'] :
    ∀ (t : Responsibility.GTree Sg O K) (r : Responsibility.Res t),
      AllLeaves (fun o => ε o ↔ ε' o) t →
        Responsibility.like ag Gr ε σ τ t r = Responsibility.like ag Gr ε' σ τ t r
  | .outcome o, _, h => by
      have h1 := h .here o rfl
      simp only [Responsibility.like, h1]
  | .decision y child, r, h =>
      like_congr_leaves (child _) (r _) fun q o hq =>
        h (.cons (.dec (if ag y ∈ Gr then σ y else τ y)) q) o hq
  | .ambiguity ι child, (i, r), h =>
      like_congr_leaves (child i) (r i) fun q o hq => h (.cons (.amb i) q) o hq
  | .chance ι p child, r, h => by
      simp only [Responsibility.like]
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      exact congrArg (p i * ·)
        (like_congr_leaves (child i) (r i) fun q o hq => h (.cons (.chn i) q) o hq)

/-- **the chain rule at a node**: if `P` marks the node at `q`, the likelihood of `ε ∩ P` is the
probability of reaching the node times the likelihood of `ε` from the node.

* `K`, `[Field K]`, `Sg`, `O`, `I`, `[DecidableEq I]`, `ag`, `Gr`, `σ`, `τ`: as in
  `like_congr_leaves`
* `ε`, `P`, `[DecidablePred ε]`, `[DecidablePred P]`: two events and their decisions
* `t`: the tree
* `r`: a resolution of the ambiguity of the tree
* `q`: a position in the tree

For a tree `t`, a resolution `r`, a position `q` of `t` and the hypothesis `Marks P q` (the
unnamed arguments), the result is `like (ε ∩ P) t r = nodeProb κ r q · like ε q.subtree
(r.restrict q)` for the profile `κ` in force: `σ` on the labels owned by the group, `τ` on the
others. -/
theorem like_and_marks (ε P : O → Prop) [DecidablePred ε] [DecidablePred P] :
    ∀ (t : Responsibility.GTree Sg O K) (r : Responsibility.Res t) (q : Responsibility.Path t),
      Marks P q →
        Responsibility.like ag Gr (fun o => ε o ∧ P o) σ τ t r =
          nodeProb (fun y => if ag y ∈ Gr then σ y else τ y) r q *
            Responsibility.like ag Gr ε σ τ q.subtree (r.restrict q)
  | t, r, .here, h => by
      rw [like_congr_leaves ag Gr σ τ (ε' := ε) t r fun q o hq =>
        ⟨fun h1 => h1.1, fun h1 => ⟨h1, h.1 q o hq⟩⟩]
      cases t <;> exact (one_mul _).symm
  | .decision y child, r, .cons (.dec a) q, h => by
      show Responsibility.like ag Gr (fun o => ε o ∧ P o) σ τ
          (child (if ag y ∈ Gr then σ y else τ y)) (r _) =
        (if (if ag y ∈ Gr then σ y else τ y) = a then
          nodeProb (fun y => if ag y ∈ Gr then σ y else τ y) (r a) q else 0) *
            Responsibility.like ag Gr ε σ τ q.subtree (Responsibility.Res.restrict (r a) q)
      by_cases ha : (if ag y ∈ Gr then σ y else τ y) = a
      · rw [ite_eq_left ha]
        subst ha
        exact like_and_marks ε P (child _) (r _) q ⟨h.1, h.2.2⟩
      · rw [ite_eq_right ha, zero_mul]
        exact like_eq_zero ag Gr _ σ τ _ _ fun p o hp hP => h.2.1 _ ha p o hp hP.2
  | .ambiguity ι child, (i, r), .cons (.amb j) q, h => by
      show Responsibility.like ag Gr (fun o => ε o ∧ P o) σ τ (child i) (r i) =
        (if i = j then nodeProb (fun y => if ag y ∈ Gr then σ y else τ y) (r j) q else 0) *
          Responsibility.like ag Gr ε σ τ q.subtree (Responsibility.Res.restrict (r j) q)
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        subst hij
        exact like_and_marks ε P (child i) (r i) q ⟨h.1, h.2.2⟩
      · rw [ite_eq_right hij, zero_mul]
        exact like_eq_zero ag Gr _ σ τ _ _ fun p o hp hP => h.2.1 i hij p o hp hP.2
  | .chance ι p child, r, .cons (.chn j) q, h => by
      show (ι.elems.map fun i =>
          p i * Responsibility.like ag Gr (fun o => ε o ∧ P o) σ τ (child i) (r i)).sum =
        p j * nodeProb (fun y => if ag y ∈ Gr then σ y else τ y) (r j) q *
          Responsibility.like ag Gr ε σ τ q.subtree (Responsibility.Res.restrict (r j) q)
      have h0 : ∀ i ∈ ι.elems, i ≠ j →
          p i * Responsibility.like ag Gr (fun o => ε o ∧ P o) σ τ (child i) (r i) = 0 :=
        fun i _ hi => by
          rw [like_eq_zero ag Gr (fun o => ε o ∧ P o) σ τ (child i) (r i)
            fun p o hp hP => h.2.1 i hi p o hp hP.2, mul_zero]
      rw [sum_map_single _ j ι.elems (nodup_elems ι) (Responsibility.Ix.mem_elems ι j) h0,
        like_and_marks ε P (child j) (r j) q ⟨h.1, h.2.2⟩, mul_assoc]
      rfl

end Tree

section View

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)

/-- **the likelihood from a node of the tree view, times the probability of reaching the node**,
is the probability in the closed model that the event happens and the play passes the node.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `x₀`: the start state
* `Gr`: the group of movers whose labels play `σ`
* `σ`, `τ`: the pure profiles of the group and of the other opened movers
* `ρ`: the resolution of ambiguity per history
* `q`: the position of a node of the view
* `ε`, `P`, `[DecidablePred ε]`, `[DecidablePred P]`: two sets of histories and their decisions
* `hm`: the hypothesis that `P` marks the node (for example the histories that begin with its
  partial history, `nodeProb_treeView`)

The result is `nodeProb κ (treeRes … ρ) q · likeAt … (treeRes … ρ) q = closedLike … κ (ε ∩ P) ρ
(rank x₀) [] x₀` for the profile `κ` in force: `σ` on the labels owned by the group, `τ` on the
others. -/
theorem nodeProb_mul_likeAt_treeView (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (Gr : Responsibility.Group S.M)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (q : Responsibility.Path (treeView G opened π x₀)) (ε P : List (Move S X) → Prop)
    [DecidablePred ε] [DecidablePred P] (hm : Marks P q) :
    nodeProb (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q *
      Responsibility.likeAt (treeOwner S (occLabels G opened x₀)) Gr ε σ τ
        (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q =
      closedLike G opened π (occLabels G opened x₀)
        (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l)
        (fun H => ε H ∧ P H) ρ (G.rank x₀) [] x₀ :=
  (like_and_marks (treeOwner S (occLabels G opened x₀)) Gr σ τ ε P _ _ q hm).symm.trans
    (like_treeView G opened π (fun H => ε H ∧ P H) hG hπ x₀ Gr σ τ ρ)

/-- **the likelihood from a node of the tree view is a conditional probability in the closed
model**, given an event that marks the node.

* `S`, `X`, `K`, `G`, `opened`, `π`, `hG`, `hπ`, `x₀`, `Gr`, `σ`, `τ`, `ρ`, `q`, `ε`, `P`, `hm`:
  as in `nodeProb_mul_likeAt_treeView`
* `h0`: the hypothesis that the probability of `P` in the closed model is not 0
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set
* `[DecidablePred P]`: the decision of `P`

The result is `likeAt … (treeRes … ρ) q = closedLike … (ε ∩ P) ρ / closedLike … P ρ`. -/
theorem likeAt_treeView_eq_div (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (Gr : Responsibility.Group S.M)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (q : Responsibility.Path (treeView G opened π x₀)) (ε P : List (Move S X) → Prop)
    [DecidablePred ε] [DecidablePred P] (hm : Marks P q)
    (h0 : closedLike G opened π (occLabels G opened x₀)
        (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) P ρ
        (G.rank x₀) [] x₀ ≠ 0) :
    Responsibility.likeAt (treeOwner S (occLabels G opened x₀)) Gr ε σ τ
        (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q =
      closedLike G opened π (occLabels G opened x₀)
          (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l)
          (fun H => ε H ∧ P H) ρ (G.rank x₀) [] x₀ /
        closedLike G opened π (occLabels G opened x₀)
          (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) P ρ
          (G.rank x₀) [] x₀ := by
  have hocc : ∀ h', G.IsHistory x₀ h' → h'.length ≤ G.rank x₀ →
      ∀ l ∈ G.decisionLabels opened h', l ∈ occLabels G opened x₀ := fun h' hh' hn l hl =>
    (mem_occLabels G opened x₀ l).2 ⟨h', hh', hn, hl⟩
  have h1 := nodeProb_mul_likeAt_treeView G opened π hG hπ x₀ Gr σ τ ρ q ε P hm
  have h2 := nodeProb_eq_closedLike G opened π _ hG hπ _ _ _ hocc q P hm
    (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) ρ
  rw [eq_div_iff h0, ← h1, ← h2, mul_comm]

end View

end SafeAgents.Resp
