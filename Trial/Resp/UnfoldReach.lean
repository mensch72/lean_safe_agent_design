import Trial.Resp.UnfoldParts

/-!
# Trial: the probabilities of reaching the nodes of the unfolded tree (task 4.1)

A node of the unfolding stands for a partial history (`PartHist`): some complete moves, then
possibly the next draw, then possibly the action at that draw.  Results, for a well-formed model
and a profile of the closed movers that is a policy:

* `unfold_marks`: for every node of the unfolding there is a partial history `s` such that the
  histories at the leaves below the node are exactly those outcomes of the tree that begin with
  `s`; for a decision node `s` ends with the draw of a decision move that has the label of the
  node; all chance nodes of the unfolding have total weight one;
* `nodeProb_eq_closedLike`: the probability of reaching the node (`nodeProb`) is the probability,
  in the closed model, of every event that marks it, hence of the set of histories that begin
  with `s`;
* `nodeProb_treeView`: the same for the view from the start state;
* `nodeProb_treeView_leavesBelow`: it is also the probability of the set of the histories at the
  leaves below the node.

A contracted node stands for several partial histories (after a draw that is certain, for
example), so `s` is not unique; the statements hold for each `s` that marks the node.
-/

namespace SafeAgents.Resp

/-! ### Every node is marked by a partial history -/

section Parts

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)

/-- **every node of the unfolding is marked by a partial history**, and the chance nodes of the
unfolding have total weight one.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `n`: the fuel
* `h`: the history so far
* `x`: the state

Its unnamed arguments are the fuel `n`, the history `h` before the state `x`, and the hypothesis
that `occ` contains the label of every decision move on a history from `x` of at most `n` moves.
The result is `ChanceOne (unfold … n h x)` and, for every position `q` of this tree, a partial
history `s` that begins with `h` and marks the node at `q`: a history at a leaf of the tree
begins with `s` iff the leaf is below `q`.  If the node is a decision node with the label `l`, then
`s` is some moves `h'` and the draw `(e, y)` of a decision move with the label `l`. -/
theorem unfold_marks (hG : G.WF) (hπ : π.IsPolicy) :
    ∀ (n : ℕ) (h : List (Move S X)) (x : X),
      (∀ h', G.IsHistory x h' → h'.length ≤ n → ∀ l ∈ G.decisionLabels opened h', l ∈ occ) →
      ChanceOne (unfold G opened π occ n h x) ∧
        ∀ q : Responsibility.Path (unfold G opened π occ n h x),
          ∃ s : PartHist S X, (∀ H, s.IsPrefix H → h <+: H) ∧ Marks s.IsPrefix q ∧
            ∀ l, q.subtree.label? = some l → ∃ h' e y, s = .drawn h' e y ∧
              G.isDecision opened e y = true ∧ G.label e y = l.1
  | 0, h, x, _ => by
      refine ⟨trivial, fun q => ⟨.moves h, fun _ hH => hH, ?_⟩⟩
      cases q with
      | here => exact ⟨⟨allLeaves_outcome (List.prefix_refl h), trivial⟩, fun _ hl => nomatch hl⟩
      | cons s q => cases s
  | n + 1, h, x, hocc => by
      by_cases ht : G.isTerminal x = true
      · have hnil : (G.pre x).normal.entries = [] := by
          have : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
          simp [FinDist.normal, FinDist.support, this]
        rw [unfold_succ, hnil]
        refine ⟨trivial, fun q => ⟨.moves h, fun _ hH => hH, ?_⟩⟩
        cases q with
        | here =>
            exact ⟨⟨allLeaves_outcome (List.prefix_refl h), trivial⟩, fun _ hl => nomatch hl⟩
        | cons s q => cases s
      have hmass : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left ht
      obtain ⟨hne, hnd⟩ := normal_entries_ok hmass
      -- the unfoldings after the moves
      have ih : ∀ p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, ∀ x',
          (G.land p.1 p.2 a).Charges x' →
          ChanceOne (unfold G opened π occ n (h ++ [⟨x, p.1, p.2, a, x'⟩]) x') ∧
            ∀ q : Responsibility.Path (unfold G opened π occ n (h ++ [⟨x, p.1, p.2, a, x'⟩]) x'),
              ∃ s : PartHist S X, (∀ H, s.IsPrefix H → h ++ [⟨x, p.1, p.2, a, x'⟩] <+: H) ∧
                Marks s.IsPrefix q ∧ ∀ l, q.subtree.label? = some l → ∃ h' e y,
                  s = .drawn h' e y ∧ G.isDecision opened e y = true ∧ G.label e y = l.1 := by
        intro p hp a ha x' hx'
        refine unfold_marks hG hπ n _ _ fun h' hh' hn l hl => ?_
        exact hocc (⟨x, p.1, p.2, a, x'⟩ :: h') ⟨rfl, ⟨hp, ha, hx'⟩, hh'⟩ (by simpa using hn) l
          (mem_decisionLabels_cons G opened _ hl)
      -- the parts after the actions
      have hafter : ∀ p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, _ := fun p hp a ha =>
        unfoldAfter_parts G opened π occ n h x p.1 p.2 a (hG.land_prob x p hp a ha).2
          fun x' hx' => (ih p hp a ha x' hx').1
      -- the parts after the draws
      have hnode : ∀ p, (G.pre x).Charges p → _ := fun p hp =>
        unfoldNode_parts G opened π occ n h x p.1 p.2 (hG.menu_ok x p hp).1 (hG.menu_ok x p hp).2
          (fun hdec => by
            obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok x p hp).1
            obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob x p hp a ha).2
            refine hocc [⟨x, p.1, p.2, a, x'⟩] ⟨rfl, ⟨hp, ha, hx'⟩, trivial⟩ (by simp) _ ?_
            rw [decisionLabels_cons_of G opened _ _ hdec]
            exact List.mem_cons_self) hπ
      have hdrawn : ∀ p, (G.pre x).Charges p →
          AllLeaves (PartHist.drawn h p.1 p.2).IsPrefix
            (unfoldNode G opened π occ n h x p.1 p.2) := by
        intro p hp
        obtain ⟨as, L, has, -, -, hl, -⟩ := hnode p hp
        refine hl _ fun a ha q o hq => ?_
        obtain ⟨m, hm, he, hy, -⟩ := (hafter p hp a (has a ha)).2.1 q o hq
        exact ⟨m, hm, he, hy⟩
      constructor
      · rw [unfold_succ]
        refine mkChance_chanceOne _ (fun t ht => ?_) ?_
        · obtain ⟨pw, hpw, rfl⟩ := List.mem_map.1 ht
          have hp := charges_of_mem_normal hpw
          obtain ⟨as, L, has, -, -, -, h1⟩ := hnode pw.1 hp
          exact h1 fun a ha => (hafter pw.1 hp a (has a ha)).1
        · rw [List.map_map]
          exact (normal_sum _).trans hmass
      intro q
      rcases mkChance_split (f := fun pw : (S.E × X) × K =>
          (pw.2, unfoldNode G opened π occ n h x pw.1.1 pw.1.2)) _ hne hnd q with
        ⟨hlab, hroot⟩ | ⟨pw, hpw, q₁, hsub₁, h₁⟩
      · exact ⟨.moves h, fun _ hH => hH,
          hroot _ (unfold_leaves_prefix G opened π occ (n + 1) h x),
          fun l hl => nomatch hlab.symm.trans hl⟩
      have hp := charges_of_mem_normal hpw
      -- an event below the draw is marked in the whole tree
      have h₁' : ∀ P : List (Move S X) → Prop,
          (∀ H, P H → (PartHist.drawn h pw.1.1 pw.1.2).IsPrefix H) → Marks P q₁ → Marks P q := by
        refine fun P hP hm => h₁ P (fun pw' hpw' hne' q' o hq' hPo => hne' ?_) hm
        obtain ⟨m, hm1, he, hy⟩ := hP o hPo
        obtain ⟨m', hm1', he', hy'⟩ := hdrawn pw'.1 (charges_of_mem_normal hpw') q' o hq'
        obtain rfl := snoc_prefix_unique hm1 hm1'
        exact normal_entries_inj hpw' hpw (Prod.ext (he'.symm.trans he) (hy'.symm.trans hy))
      obtain ⟨as, L, has, hL, hsplit, -, -⟩ := hnode pw.1 hp
      rcases hsplit q₁ with ⟨hlab, hroot⟩ | ⟨a, ha, q₂, hsub₂, h₂⟩
      · refine ⟨.drawn h pw.1.1 pw.1.2, fun _ ⟨_, hm, _⟩ => prefix_of_snoc hm,
          h₁' _ (fun _ hH => hH) (hroot _ (hdrawn pw.1 hp)), fun l hl => ?_⟩
        have hl' := (congrArg Responsibility.GTree.label? hsub₁).symm.trans hl
        exact ⟨h, pw.1.1, pw.1.2, rfl, hL l (hlab.symm.trans hl')⟩
      -- an event below the action is marked in the whole tree
      have h₂' : ∀ P : List (Move S X) → Prop,
          (∀ H, P H → (PartHist.acted h pw.1.1 pw.1.2 a).IsPrefix H) →
            Marks P q₂ → Marks P q := by
        refine fun P hP hm => h₁' P (fun H hH => ?_)
          (h₂ P (fun b hb hne' q' o hq' hPo => hne' ?_) hm)
        · obtain ⟨m, hm1, he, hy, -⟩ := hP H hH
          exact ⟨m, hm1, he, hy⟩
        · obtain ⟨m, hm1, -, -, hma⟩ := hP o hPo
          obtain ⟨m', hm1', -, -, hma'⟩ := (hafter pw.1 hp b (has b hb)).2.1 q' o hq'
          obtain rfl := snoc_prefix_unique hm1 hm1'
          exact hma'.symm.trans hma
      obtain ⟨-, hacted, hsplit'⟩ := hafter pw.1 hp a (has a ha)
      rcases hsplit' q₂ with ⟨hlab, hroot⟩ | ⟨xw, hxw, q₃, hsub₃, h₃⟩
      · refine ⟨.acted h pw.1.1 pw.1.2 a, fun _ ⟨_, hm, _⟩ => prefix_of_snoc hm,
          h₂' _ (fun _ hH => hH) (hroot _ hacted), fun l hl => ?_⟩
        have hl' := (congrArg Responsibility.GTree.label? (hsub₁.trans hsub₂)).symm.trans hl
        exact nomatch hlab.symm.trans hl'
      obtain ⟨s, hs, hm, hl⟩ :=
        (ih pw.1 hp a (has a ha) xw.1 (charges_of_mem_normal hxw)).2 q₃
      refine ⟨s, fun H hH => prefix_of_snoc (hs H hH),
        h₂' _ (fun H hH => ⟨_, hs H hH, rfl, rfl, rfl⟩)
          (h₃ _ (fun xw' hxw' hne' q' o hq' hPo => hne' ?_) hm),
        fun l h' => hl l ((congrArg Responsibility.GTree.label?
          (hsub₁.trans (hsub₂.trans hsub₃))).symm.trans h')⟩
      have hmv := snoc_prefix_unique (hs o hPo)
        (unfold_leaves_prefix G opened π occ n _ _ q' o hq')
      exact normal_entries_inj hxw' hxw (congrArg Move.dst hmv).symm

end Parts

/-! ### The probabilities of reaching the nodes -/

section Below

variable {K : Type} {Sg : Responsibility.Sig} {O : Type}

/-- the outcomes at the leaves below a node.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `t`: the tree
* `q`: the position of the node in `t`

The result is the set of the outcomes `o` of the subtree at `q`. -/
def leavesBelow {t : Responsibility.GTree Sg O K} (q : Responsibility.Path t) : O → Prop :=
  fun o => ∃ p : Responsibility.Path q.subtree, p.outcome? = some o

/-- `OffPath` is kept by smaller events.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `P`, `Q`, `h`: two events and the hypothesis that `Q` is contained in `P`
* `t`: the tree
* `q`: a position in the tree

For a position `q` of a tree (the unnamed argument), the result is
`OffPath P q → OffPath Q q`. -/
theorem OffPath.mono {P Q : O → Prop} (h : ∀ o, Q o → P o) :
    ∀ {t : Responsibility.GTree Sg O K} (q : Responsibility.Path t), OffPath P q → OffPath Q q
  | _, .here, _ => trivial
  | .decision _ _, .cons (.dec _) q, hq =>
      ⟨fun b hb p o hp hQ => hq.1 b hb p o hp (h o hQ), OffPath.mono h q hq.2⟩
  | .ambiguity _ _, .cons (.amb _) q, hq =>
      ⟨fun b hb p o hp hQ => hq.1 b hb p o hp (h o hQ), OffPath.mono h q hq.2⟩
  | .chance _ _ _, .cons (.chn _) q, hq =>
      ⟨fun b hb p o hp hQ => hq.1 b hb p o hp (h o hQ), OffPath.mono h q hq.2⟩

/-- if some event marks a node, then the set of the outcomes below the node marks it.

* `K`, `Sg`, `O`: the scalars, the tree signature, the outcomes
* `t`, `q`: the tree and the position of the node
* `P`, `h`: an event and the hypothesis that it marks the node

The result is `Marks (leavesBelow q) q`. -/
theorem Marks.leavesBelow {t : Responsibility.GTree Sg O K} {q : Responsibility.Path t}
    {P : O → Prop} (h : Marks P q) : Marks (leavesBelow q) q :=
  ⟨fun p _ hp => ⟨p, hp⟩, OffPath.mono (fun o ⟨p, hp⟩ => h.1 p o hp) q h.2⟩

end Below

section Reach

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)

/-- **the probability of reaching a node of the unfolding** is the probability, in the closed
model, of every event that marks the node.

* `S`, `X`, `K`, `G`, `opened`, `π`: as in `unfold`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `occ`: the labels of the tree signature
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `n`, `h`, `x`: the fuel, the history and the state
* `hocc`: the hypothesis that `occ` contains the label of every decision move on a history from
  `x` of at most `n` moves
* `q`: the position of a node
* `ε`, `[DecidablePred ε]`: a set of histories and its decision
* `hm`: the hypothesis that `ε` marks the node
* `κ`: the pure profile of the opened movers
* `ρ`: the resolution of ambiguity per history

The result is `nodeProb κ (treeRes … n ρ h x) q = closedLike … κ ε ρ n h x`. -/
theorem nodeProb_eq_closedLike (occ : List S.Label) (hG : G.WF) (hπ : π.IsPolicy) (n : ℕ)
    (h : List (Move S X)) (x : X)
    (hocc : ∀ h', G.IsHistory x h' → h'.length ≤ n → ∀ l ∈ G.decisionLabels opened h', l ∈ occ)
    (q : Responsibility.Path (unfold G opened π occ n h x)) (ε : List (Move S X) → Prop)
    [DecidablePred ε] (hm : Marks ε q) (κ : Responsibility.Profile (treeSig S occ))
    (ρ : HistRes S X) :
    nodeProb κ (treeRes G opened π occ n ρ h x) q =
      closedLike G opened π occ κ ε ρ n h x := by
  have h1 := like_eq_nodeProb (treeOwner S occ) ∅ ε κ κ _ (treeRes G opened π occ n ρ h x) q
    (unfold_marks G opened π occ hG hπ n h x hocc).1 hm
  have h2 := like_unfold G opened π occ ∅ ε κ κ hG hπ n ρ h x hocc
  simp only [ite_self] at h1 h2
  exact h1.symm.trans h2

/-- **Correctness of the tree view, probabilities of reaching the nodes** (task 4.1): every node
of the view of a well-formed model stands for a partial history `s`, and the probability of
reaching it is the probability, in the closed model from the start state, of the set of the
histories that begin with `s`.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `x₀`: the start state
* `q`: the position of a node of the view

The result is a partial history `s` with three properties: the histories at the leaves below `q`
begin with `s` and those at the other leaves do not (`Marks`); if `q` is a decision node with the
label `l`, then `s` is some moves `h'` and the draw `(e, y)` of a decision move with the label `l`;
and for every pure profile `κ` of the opened movers and every resolution `ρ` of ambiguity per
history `nodeProb κ (treeRes … ρ) q = closedLike … κ s.IsPrefix ρ (rank x₀) [] x₀`. -/
theorem nodeProb_treeView (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (q : Responsibility.Path (treeView G opened π x₀)) :
    ∃ s : PartHist S X, Marks s.IsPrefix q ∧
      (∀ l, q.subtree.label? = some l → ∃ h' e y, s = .drawn h' e y ∧
        G.isDecision opened e y = true ∧ G.label e y = l.1) ∧
      ∀ (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X),
        nodeProb κ (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q =
          closedLike G opened π (occLabels G opened x₀) κ s.IsPrefix ρ (G.rank x₀) [] x₀ := by
  have hocc : ∀ h', G.IsHistory x₀ h' → h'.length ≤ G.rank x₀ →
      ∀ l ∈ G.decisionLabels opened h', l ∈ occLabels G opened x₀ := fun h' hh' hn l hl =>
    (mem_occLabels G opened x₀ l).2 ⟨h', hh', hn, hl⟩
  obtain ⟨s, -, hm, hl⟩ := (unfold_marks G opened π _ hG hπ (G.rank x₀) [] x₀ hocc).2 q
  exact ⟨s, hm, hl, nodeProb_eq_closedLike G opened π _ hG hπ _ _ _ hocc q s.IsPrefix hm⟩

open Classical in
/-- **the probability of reaching a node of the tree view** is the probability, in the closed
model, of the set of the histories at the leaves below the node.

* `S`, `X`, `K`, `G`, `opened`, `π`, `hG`, `hπ`, `x₀`, `q`: as in `nodeProb_treeView`
* `κ`: the pure profile of the opened movers
* `ρ`: the resolution of ambiguity per history
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights, and equality tests

The result is `nodeProb κ (treeRes … ρ) q = closedLike … κ (leavesBelow q) ρ (rank x₀) [] x₀`. -/
theorem nodeProb_treeView_leavesBelow (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (q : Responsibility.Path (treeView G opened π x₀))
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X) :
    nodeProb κ (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) q =
      closedLike G opened π (occLabels G opened x₀) κ (leavesBelow q) ρ (G.rank x₀) [] x₀ := by
  have hocc : ∀ h', G.IsHistory x₀ h' → h'.length ≤ G.rank x₀ →
      ∀ l ∈ G.decisionLabels opened h', l ∈ occLabels G opened x₀ := fun h' hh' hn l hl =>
    (mem_occLabels G opened x₀ l).2 ⟨h', hh', hn, hl⟩
  obtain ⟨s, -, hm, -⟩ := (unfold_marks G opened π _ hG hπ (G.rank x₀) [] x₀ hocc).2 q
  exact nodeProb_eq_closedLike G opened π _ hG hπ _ _ _ hocc q _ hm.leavesBelow κ ρ

end Reach

end SafeAgents.Resp
