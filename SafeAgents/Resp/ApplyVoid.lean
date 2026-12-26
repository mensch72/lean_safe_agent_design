import SafeAgents.Resp.ApplyPlay
import SafeAgents.Resp.UnfoldAttain

/-!
# No responsibility voids on models without uncertainty (task 4.2)

The library's axiom (NRV), "no responsibility voids", speaks of trees without chance and
ambiguity nodes.  Its hypotheses are derived from the model:

* `NoUncertainty`: after every history from the start state the next move is determined by the
  choice of an opened mover (no chance, no ambiguity, closed movers that play a pure action);
* `treeView_noUncertainty`: then the tree view has no chance and no ambiguity node;
* `view_NRV`: for a measure with (NRV), if the opened movers can avoid the outcome set, then for
  every play in it some group bears backward responsibility;
* `noVoid_clbodm`, `noVoid_odquws`: the instances for the variants 0 and 3;
  `viewRb_lbods_allAgents`: for variant 1 all deciding movers together bear exactly 1;
* `viewRb_lbods_le_odquws`: on such models variant 1 is at most variant 3, for a group that owns
  every decision.

The library shows (NRV) to fail for the variants 2 and 4 (over ℚ, `quwods_not_NRV`,
`odquwns_not_NRV`); nothing is claimed for them here.
-/

namespace SafeAgents.Resp

/-! ### Trees without uncertainty -/

section Tree

variable {K : Type} {Sg : Responsibility.Sig} {O : Type}

/-- a contracted chance node over at most one branch has no uncertainty.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `[Zero K]`: the default weight 0
* `d`: the default tree
* `hd`: the hypothesis that `d` has no uncertainty
* `l`: the list of (weight, subtree) pairs

With the hypotheses that `l` has at most one entry and that the subtrees in `l` have no
uncertainty (the unnamed arguments), the result is `(mkChance d l).noUncertainty = true`. -/
theorem mkChance_noUncertainty [Zero K] {d : Responsibility.GTree Sg O K}
    (hd : d.noUncertainty = true) :
    ∀ l : List (K × Responsibility.GTree Sg O K), l.length ≤ 1 →
      (∀ p ∈ l, p.2.noUncertainty = true) → (mkChance d l).noUncertainty = true
  | [], _, _ => hd
  | [p], _, h => h p List.mem_cons_self
  | _ :: _ :: _, hl, _ => absurd hl (by simp)

/-- a contracted ambiguity node over at most one successor has no uncertainty.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `d`: the default tree
* `hd`: the hypothesis that `d` has no uncertainty
* `l`: the list of subtrees

With the hypotheses that `l` has at most one entry and that the subtrees in `l` have no
uncertainty (the unnamed arguments), the result is `(mkAmbiguity d l).noUncertainty = true`. -/
theorem mkAmbiguity_noUncertainty {d : Responsibility.GTree Sg O K}
    (hd : d.noUncertainty = true) :
    ∀ l : List (Responsibility.GTree Sg O K), l.length ≤ 1 →
      (∀ t ∈ l, t.noUncertainty = true) → (mkAmbiguity d l).noUncertainty = true
  | [], _, _ => hd
  | [t], _, h => h t List.mem_cons_self
  | _ :: _ :: _, hl, _ => absurd hl (by simp)

/-- an event that is certain at the root of a tree contains every outcome of the tree.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `ε`, `[DecidablePred ε]`: the event and its decision
* `t`: the tree

With the hypothesis `t.certain ε = true` (the last unnamed argument), the result is that every
outcome of `t` lies in `ε`. -/
theorem allLeaves_of_certain (ε : O → Prop) [DecidablePred ε] :
    ∀ t : Responsibility.GTree Sg O K, t.certain ε = true → AllLeaves ε t
  | .outcome o, h => allLeaves_outcome (of_decide_eq_true h)
  | .decision y child, h => fun q o hq => by
      cases q with
      | here => exact nomatch hq
      | cons s q => cases s with
        | dec a =>
            exact allLeaves_of_certain ε (child a)
              (List.all_eq_true.1 h a (Responsibility.Ix.mem_elems _ a)) q o hq
  | .ambiguity ι child, h => fun q o hq => by
      cases q with
      | here => exact nomatch hq
      | cons s q => cases s with
        | amb i =>
            exact allLeaves_of_certain ε (child i)
              (List.all_eq_true.1 h i (Responsibility.Ix.mem_elems _ i)) q o hq
  | .chance ι p child, h => fun q o hq => by
      cases q with
      | here => exact nomatch hq
      | cons s q => cases s with
        | chn i =>
            exact allLeaves_of_certain ε (child i)
              (List.all_eq_true.1 h i (Responsibility.Ix.mem_elems _ i)) q o hq

end Tree

/-! ### Models without uncertainty -/

section Model

variable {S : GameSig} {X K : Type}

/-- **No uncertainty besides the choices of the opened movers** on the histories from `x₀`: the
draw is certain, the landing state is certain after an action, the ambiguity agent has no real
choice, and a closed player's policy is pure where the player moves.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Zero K]`: the weight 0
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state

The result is a proposition, the conjunction of the fields below. -/
structure NoUncertainty [Zero K] (G : EventGameForm S X K) (opened : S.M → Bool)
    (π : Profile S K) (x₀ : X) : Prop where
  /-- two moves after the same history have the same draw

  * `S`, `X`, `K`, `[Zero K]`, `G`, `opened`, `π`, `x₀`: as in `NoUncertainty`
  * `self`: the proof of the proposition
  * `h`: the history
  * `m`, `m'`: the two moves -/
  draw : ∀ h m m', G.IsHistory x₀ (h ++ [m]) → G.IsHistory x₀ (h ++ [m']) →
    m.e = m'.e ∧ m.y = m'.y
  /-- two moves after the same history with the same draw and the same action land in the same
  state

  * `S`, `X`, `K`, `[Zero K]`, `G`, `opened`, `π`, `x₀`: as in `NoUncertainty`
  * `self`: the proof of the proposition
  * `h`: the history
  * `m`, `m'`: the two moves -/
  land : ∀ h m m', G.IsHistory x₀ (h ++ [m]) → G.IsHistory x₀ (h ++ [m']) →
    m.e = m'.e → m.y = m'.y → m.a = m'.a → m.dst = m'.dst
  /-- the ambiguity agent has at most one action where it moves

  * `S`, `X`, `K`, `[Zero K]`, `G`, `opened`, `π`, `x₀`: as in `NoUncertainty`
  * `self`: the proof of the proposition
  * `h`: the history
  * `m`: the move of the ambiguity agent -/
  ambiguity : ∀ h m, G.IsHistory x₀ (h ++ [m]) → S.kind (S.owner m.e) = .ambiguity →
    (G.menuAt m.e m.y).length ≤ 1
  /-- a closed player's policy charges one action at most where the player moves

  * `S`, `X`, `K`, `[Zero K]`, `G`, `opened`, `π`, `x₀`: as in `NoUncertainty`
  * `self`: the proof of the proposition
  * `h`: the history
  * `m`: the move of the closed player
  * bound in the statement: two actions -/
  closed : ∀ h m, G.IsHistory x₀ (h ++ [m]) → S.kind (S.owner m.e) = .player →
    opened (S.owner m.e) = false → ∀ a a', (π m.e (G.infoAt m.e m.y)).Charges a →
      (π m.e (G.infoAt m.e m.y)).Charges a' → a = a'

/-- a model without uncertainty from a state has none from the state after a move.

* `S`, `X`, `K`, `[Zero K]`, `G`, `opened`, `π`: as in `NoUncertainty`
* `m`: the move
* `hm`: the hypothesis that `m` is a move of `G`
* `h`: the hypothesis `NoUncertainty G opened π m.src`

The result is `NoUncertainty G opened π m.dst`. -/
theorem NoUncertainty.step [Zero K] {G : EventGameForm S X K} {opened : S.M → Bool}
    {π : Profile S K} {m : Move S X} (hm : G.IsMove m) (h : NoUncertainty G opened π m.src) :
    NoUncertainty G opened π m.dst where
  draw h' m₁ m₂ h₁ h₂ := h.draw (m :: h') m₁ m₂ ⟨rfl, hm, h₁⟩ ⟨rfl, hm, h₂⟩
  land h' m₁ m₂ h₁ h₂ := h.land (m :: h') m₁ m₂ ⟨rfl, hm, h₁⟩ ⟨rfl, hm, h₂⟩
  ambiguity h' m₁ h₁ := h.ambiguity (m :: h') m₁ ⟨rfl, hm, h₁⟩
  closed h' m₁ h₁ := h.closed (m :: h') m₁ ⟨rfl, hm, h₁⟩

/-- the canonical list of a weighted list that charges one point at most has at most one entry.

* `K`, `[Field K]`, `[DecidableEq K]`: the scalars, their arithmetic and equality test
* `α`, `[DecidableEq α]`: the points and their equality test
* `d`: the weighted list
* `h`: the hypothesis that `d` charges at most one point

The result is `d.normal.entries.length ≤ 1`. -/
theorem length_normal_le_one [Field K] [DecidableEq K] {α : Type} [DecidableEq α]
    {d : FinDist K α} (h : ∀ a b, d.Charges a → d.Charges b → a = b) :
    d.normal.entries.length ≤ 1 := by
  have hnd := nodup_normal_entries d
  have hc : ∀ p ∈ d.normal.entries, ∀ p' ∈ d.normal.entries, p = p' := fun p hp p' hp' =>
    normal_entries_inj hp hp' (h _ _ (charges_of_mem_normal hp) (charges_of_mem_normal hp'))
  revert hnd hc
  match d.normal.entries with
  | [] => intro _ _; simp
  | [p] => intro _ _; simp
  | p :: p' :: l =>
      intro hnd hc
      have := hc p List.mem_cons_self p' (List.mem_cons_of_mem _ List.mem_cons_self)
      exact absurd (this ▸ List.mem_cons_self) (List.nodup_cons.1 hnd).1

variable [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)

/-- **the unfolding of a model without uncertainty has no chance and no ambiguity node**.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `occ`: the labels of the tree signature
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is on the menus
* `n`: the fuel
* `h`: the history before the state
* `x`: the state

With the hypothesis `NoUncertainty G opened π x` (the last unnamed argument), the result is
`(unfold G opened π occ n h x).noUncertainty = true`. -/
theorem unfold_noUncertainty (hG : G.WF) (hπ : π.OnMenu) :
    ∀ (n : ℕ) (h : List (Move S X)) (x : X), NoUncertainty G opened π x →
      (unfold G opened π occ n h x).noUncertainty = true
  | 0, _, _, _ => rfl
  | n + 1, h, x, hN => by
      have hmove : ∀ p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, ∀ x',
          (G.land p.1 p.2 a).Charges x' → G.IsMove ⟨x, p.1, p.2, a, x'⟩ :=
        fun p hp a ha x' hx' => ⟨hp, ha, hx'⟩
      have hsome : ∀ p, (G.pre x).Charges p → ∃ a ∈ G.menuAt p.1 p.2, ∃ x',
          (G.land p.1 p.2 a).Charges x' := fun p hp => by
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok x p hp).1
        exact ⟨a, ha, exists_charges_of_mass (hG.land_prob x p hp a ha).2⟩
      have hafter : ∀ p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2,
          (unfoldAfter G opened π occ n h x p.1 p.2 a).noUncertainty = true := by
        intro p hp a ha
        refine mkChance_noUncertainty rfl _ ?_ fun t ht => ?_
        · rw [List.length_map]
          exact length_normal_le_one fun x₁ x₂ h₁ h₂ =>
            hN.land [] ⟨x, p.1, p.2, a, x₁⟩ ⟨x, p.1, p.2, a, x₂⟩
              ⟨rfl, hmove p hp a ha _ h₁, trivial⟩ ⟨rfl, hmove p hp a ha _ h₂, trivial⟩ rfl rfl rfl
        · obtain ⟨xw, hxw, rfl⟩ := List.mem_map.1 ht
          have hm := hmove p hp a ha _ (charges_of_mem_normal hxw)
          exact unfold_noUncertainty hG hπ n _ _ (NoUncertainty.step hm hN)
      have hnode : ∀ p, (G.pre x).Charges p →
          (unfoldNode G opened π occ n h x p.1 p.2).noUncertainty = true := by
        intro p hp
        obtain ⟨a₀, ha₀, x₀', hx₀'⟩ := hsome p hp
        have hh : G.IsHistory x ([] ++ [⟨x, p.1, p.2, a₀, x₀'⟩]) :=
          ⟨rfl, hmove p hp a₀ ha₀ _ hx₀', trivial⟩
        have htake : (mkAmbiguity (.outcome h) (((G.menuAt p.1 p.2).take 1).map
            (unfoldAfter G opened π occ n h x p.1 p.2))).noUncertainty = true := by
          refine mkAmbiguity_noUncertainty rfl _ (by simp) fun t ht => ?_
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
          exact hafter p hp a (List.mem_of_mem_take ha)
        have hopt : ∀ o : Option S.A,
            (∀ a, o = some a → (unfoldAfter G opened π occ n h x p.1 p.2 a).noUncertainty = true) →
              (match o with
                | some a => unfoldAfter G opened π occ n h x p.1 p.2 a
                | none => .outcome h).noUncertainty = true := by
          rintro (_ | a) ho
          · rfl
          · exact ho a rfl
        unfold unfoldNode
        cases hk : S.kind (S.owner p.1) with
        | ambiguity =>
            refine mkAmbiguity_noUncertainty rfl _ ?_ fun t ht => ?_
            · rw [List.length_map]
              exact hN.ambiguity [] _ hh hk
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
              exact hafter p hp a ha
        | chance => exact htake
        | player =>
            dsimp only
            split_ifs with hd hl ho
            · exact List.all_eq_true.2 fun i _ =>
                hopt _ fun a ha => hafter p hp a (List.mem_of_getElem? ha)
            · rfl
            · exact htake
            · refine mkChance_noUncertainty rfl _ ?_ fun t ht => ?_
              · rw [List.length_map]
                exact length_normal_le_one
                  (hN.closed [] _ hh hk (Bool.not_eq_true _ ▸ ho))
              · obtain ⟨aw, haw, rfl⟩ := List.mem_map.1 ht
                exact hafter p hp aw.1 (hπ _ _ _ (charges_of_mem_normal haw))
      rw [unfold_succ]
      refine mkChance_noUncertainty rfl _ ?_ fun t ht => ?_
      · rw [List.length_map]
        refine length_normal_le_one fun p₁ p₂ h₁ h₂ => ?_
        obtain ⟨a₁, ha₁, x₁, hx₁⟩ := hsome p₁ h₁
        obtain ⟨a₂, ha₂, x₂, hx₂⟩ := hsome p₂ h₂
        have := hN.draw [] ⟨x, p₁.1, p₁.2, a₁, x₁⟩ ⟨x, p₂.1, p₂.2, a₂, x₂⟩
          ⟨rfl, hmove p₁ h₁ a₁ ha₁ _ hx₁, trivial⟩ ⟨rfl, hmove p₂ h₂ a₂ ha₂ _ hx₂, trivial⟩
        exact Prod.ext this.1 this.2
      · obtain ⟨pw, hpw, rfl⟩ := List.mem_map.1 ht
        exact hnode pw.1 (charges_of_mem_normal hpw)

/-- **the tree view of a model without uncertainty has no chance and no ambiguity node**: the
hypothesis of the library's (NRV), from a property of the model.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`, `G`,
  `opened`, `π`, `hG`: as in `unfold_noUncertainty`
* `hπ`: the hypothesis that `π` is on the menus
* `x₀`: the start state
* `hN`: the hypothesis that the model has no uncertainty from `x₀` besides the choices of the
  opened movers

The result is `(treeView G opened π x₀).noUncertainty = true`. -/
theorem treeView_noUncertainty (hG : G.WF) (hπ : π.OnMenu) {x₀ : X}
    (hN : NoUncertainty G opened π x₀) : (treeView G opened π x₀).noUncertainty = true :=
  unfold_noUncertainty G opened π _ hG hπ _ _ _ hN

end Model

/-! ### No responsibility voids -/

section Void

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X] {R : Responsibility.RF K}
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

omit [IsStrictOrderedRing K] in
/-- if the complement of the outcome set is possible in the closed model, the outcome set is not
certain in the tree view.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `ε`, `[DecidablePred ε]`: the outcome set and its decision
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `κ`: a pure profile of the opened movers
* `ρ`: a resolution of ambiguity per history
* `h`: the hypothesis that the complement of `ε` has a probability that is not 0 under `κ`, `ρ`

The result is `(treeView G opened π x₀).certain ε = false`. -/
theorem certain_eq_false_of_closedLike (hG : G.WF) (hπ : π.IsPolicy)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (h : closedLike G opened π (occLabels G opened x₀) κ (fun H => ¬ ε H) ρ (G.rank x₀) [] x₀ ≠
      0) : (treeView G opened π x₀).certain ε = false := by
  obtain ⟨H, q, hH, hq⟩ := exists_leaf_of_closedLike G opened π x₀ hG hπ _ κ ρ h
  rw [Bool.eq_false_iff]
  exact fun hc => hH (allLeaves_of_certain ε _ hc q H hq)

/-- **no responsibility voids on a model without uncertainty**, for a measure with the
library's axiom (NRV): if the opened movers can avoid the outcome set, then for every play in it
some group bears backward responsibility.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq K]`, `[DecidableEq X]`: the equality tests of the view
* `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`: as in
  `certain_eq_false_of_closedLike`
* `R`: the measure
* `hR`: the hypothesis that `R` has (NRV)
* `hL`: the hypothesis that no label of an opened mover recurs on a history from `x₀`
* `hN`: the hypothesis that the model has no uncertainty from `x₀` besides the choices of the
  opened movers
* `κ`, `ρ`, `hav`: a pure profile of the opened movers, a resolution of ambiguity and the
  hypothesis that under them the complement of `ε` has a probability that is not 0
* `q`, `H`, `hq`: a leaf of the view, its history and the hypothesis `q.outcome? = some H`
* `hH`: the hypothesis that the play `H` is in `ε`

The result is a group `Gr` that is not empty, with `0 < R_b(Gr; H)`. -/
theorem view_NRV (hR : R.NRV) (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (hN : NoUncertainty G opened π x₀)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (hav : closedLike G opened π (occLabels G opened x₀) κ (fun H => ¬ ε H) ρ (G.rank x₀) [] x₀ ≠
      0) (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H) (hH : ε H) :
    ∃ Gr : Responsibility.Group S.M, Gr.Nonempty ∧ 0 < viewRb R G opened π x₀ ε Gr q :=
  hR _ _ _ (treeView_wf G opened π x₀ hG hπ hL) ε (treeView_noUncertainty G opened π hG hπ.1 hN)
    (certain_eq_false_of_closedLike G opened π x₀ ε hG hπ κ ρ hav) q ⟨H, hq, hH⟩

/-- **variant 0 has no voids on a model without uncertainty.**  The instance of `view_NRV` for the
library's `clbodm_NRV`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `hN`,
  `κ`, `ρ`, `hav`, `q`, `H`, `hq`, `hH`: as in `view_NRV`

The result is a group `Gr` that is not empty, with `0 < R_b(Gr; H)` for the measure `clbodm K`
(variant 0, strict causation). -/
theorem noVoid_clbodm (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (hN : NoUncertainty G opened π x₀)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (hav : closedLike G opened π (occLabels G opened x₀) κ (fun H => ¬ ε H) ρ (G.rank x₀) [] x₀ ≠
      0) (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H) (hH : ε H) :
    ∃ Gr : Responsibility.Group S.M,
      Gr.Nonempty ∧ 0 < viewRb (Responsibility.clbodm K) G opened π x₀ ε Gr q :=
  view_NRV G opened π x₀ ε Responsibility.clbodm_NRV hG hπ hL hN κ ρ hav q hq hH

/-- **variant 3 has no voids on a model without uncertainty.**  The instance of `view_NRV` for the
library's `odquws_NRV`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `hN`,
  `κ`, `ρ`, `hav`, `q`, `H`, `hq`, `hH`: as in `view_NRV`

The result is a group `Gr` that is not empty, with `0 < R_b(Gr; H)` for the measure
`odquws (ownerInfos K)` (variant 3, risk taken). -/
theorem noVoid_odquws (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (hN : NoUncertainty G opened π x₀)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (hav : closedLike G opened π (occLabels G opened x₀) κ (fun H => ¬ ε H) ρ (G.rank x₀) [] x₀ ≠
      0) (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H) (hH : ε H) :
    ∃ Gr : Responsibility.Group S.M, Gr.Nonempty ∧
      0 < viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q :=
  view_NRV G opened π x₀ ε Responsibility.odquws_NRV hG hπ hL hN κ ρ hav q hq hH

/-- **variant 1: all deciding movers together bear exactly 1 on a model without uncertainty**, for
every play in an outcome set that they can avoid.  From the library's `Rb_lbods_allAgents`; it
contains the no-void statement for variant 1 (`lbods_NRV`).

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `hN`,
  `κ`, `ρ`, `hav`, `q`, `H`, `hq`, `hH`: as in `view_NRV`

The result is `R_b(Gr; H) = 1` for the measure `lbods K` (variant 1) and the group `Gr` of the
owners of the labels in `occLabels G opened x₀`, the library's `allAgents`. -/
theorem viewRb_lbods_allAgents (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (hN : NoUncertainty G opened π x₀)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X)
    (hav : closedLike G opened π (occLabels G opened x₀) κ (fun H => ¬ ε H) ρ (G.rank x₀) [] x₀ ≠
      0) (q : Responsibility.Path (treeView G opened π x₀)) {H : List (Move S X)}
    (hq : q.outcome? = some H) (hH : ε H) :
    viewRb (Responsibility.lbods K) G opened π x₀ ε
      (Responsibility.allAgents (treeOwner S (occLabels G opened x₀))
        (treeSig S (occLabels G opened x₀))) q = 1 :=
  Responsibility.Rb_lbods_allAgents _ ε (treeView_wf G opened π x₀ hG hπ hL)
    (treeView_noUncertainty G opened π hG hπ.1 hN)
    (certain_eq_false_of_closedLike G opened π x₀ ε hG hπ κ ρ hav) q ⟨H, hq, hH⟩

/-- **variant 1 is at most variant 3** on a model without uncertainty, for a group that makes
every decision: the caused increase in guaranteed likelihood is at most the risk taken.  From the
library's `Rb_lbods_le_Rb_odquws`.

* `S`, `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`,
  `[DecidableEq X]`, `G`, `opened`, `π`, `x₀`, `ε`, `[DecidablePred ε]`, `hG`, `hπ`, `hL`, `hN`: as
  in `view_NRV`
* `Gr`: the group
* `hown`: the hypothesis that on every history from `x₀` every decision move of an opened mover
  is made by a member of `Gr`
* `q`: a position of the view

The result is `R_b(Gr; q)` for `lbods K` (variant 1) `≤` `R_b(Gr; q)` for
`odquws (ownerInfos K)` (variant 3). -/
theorem viewRb_lbods_le_odquws (hG : G.WF) (hπ : π.IsPolicy)
    (hL : G.NoAbsentMindedness opened x₀) (hN : NoUncertainty G opened π x₀)
    (Gr : Responsibility.Group S.M)
    (hown : ∀ h, G.IsHistory x₀ h → ∀ m ∈ h, G.isDecision opened m.e m.y = true →
      S.owner m.e ∈ Gr) (q : Responsibility.Path (treeView G opened π x₀)) :
    viewRb (Responsibility.lbods K) G opened π x₀ ε Gr q ≤
      viewRb (Responsibility.odquws (Responsibility.ownerInfos K)) G opened π x₀ ε Gr q := by
  refine Responsibility.Rb_lbods_le_Rb_odquws _ Gr ε (treeView_wf G opened π x₀ hG hπ hL)
    (treeView_noUncertainty G opened π hG hπ.1 hN) (fun l => ?_) q
  obtain ⟨h, hh, -, hl⟩ := (mem_occLabels G opened x₀ l.1).1 l.2
  obtain ⟨m, hm, hml⟩ := List.mem_map.1 hl
  obtain ⟨hm, hd⟩ := List.mem_filter.1 hm
  have h1 := hown h hh m hm hd
  have he : m.e = l.1.1 := congrArg Prod.fst hml
  rw [he] at h1
  exact h1

end Void

end SafeAgents.Resp
