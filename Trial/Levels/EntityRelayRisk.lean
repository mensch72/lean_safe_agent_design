import Trial.Levels.EntityRisk

/-!
# A player that acts for a group as one: the risk taken (trial, for review)

Plan task 6.6, second round. Variant 3 of the measures of responsibility adds up, over the acts of
the group on a play, the risk that each act takes: the greatest loss, over all scenarios and all
nodes that the one who moves cannot tell apart, between the least likelihood of the undesired
outcomes that the group could still reach before the act and after it. The first round had one
example for a player that makes one move in place of two moves of its members (`oneMove_odquws`: 1
against 2). Here is what holds for all trees, for any number of moves and any number of members
(`carried`, `EntityRelay.lean`):

* **`degree_carried_le`**: if every plan of the player is what some plans of its members amount to
  (`Covers`), then the backward degree of the player on a play is **at most** the group degree of
  its members.
* **`degree_carried_eq_iff`**: the two are equal exactly if for every act of the player on the play
  there is **one** scenario and one node in which each of the members' acts that carry it out takes
  its greatest risk (`Relay.Way.Attains`).
* The reason is `riskOf_le`: in one scenario the losses of the members' acts add up to the loss of
  the player's act, and a greatest sum is at most the sum of the greatest terms.

The condition on the plans is needed: `EntityRelayEx.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Technical
definitions: `Relay.Way.Attains`, `OneScenario`.
-/

namespace SafeAgents

open Responsibility (GTree Path Res Step like pmin)

namespace Entity

/-! ### Along the moves of the members -/

section Risk

variable {S : Responsibility.Sig} {I O K : Type} [DecidableEq I] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] (ag : Responsibility.OwnerMap S I) (G : Responsibility.Group I)
  (ε : Responsibility.Event O) [DecidablePred ε]

/-- **Each of the acts on a way takes its greatest risk in the given scenario.**

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[DecidablePred ε]`: equality in `I` can be
  decided; `K` is a field; `K` is linearly ordered; it can be decided whether `ε` holds
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`, `τ`: as in `least`
* `T`: the whole tree of the members
* `A`: the acts of the player (implicit)
* `u`, `r`: what follows each act of the player, and a resolution of what is ambiguous there
* `m`, `b`: how the acts are carried out, and the act of the player (implicit)
* the unnamed argument: the way

The result is a proposition: at each move the least likelihood rises by `riskOf` of the act. -/
def Relay.Way.Attains (T : GTree S O K) (τ : Responsibility.Profile S) {A : Type}
    (u : A → GTree S O K) (r : ∀ b, Res (u b)) :
    {m : Relay S A} → {b : A} → Relay.Way m b → Prop
  | _, _, .done _ => True
  | _, _, .move (z := z) (next := next) a w =>
      least ag G ε τ ((next a).tree u) ((next a).res u r) -
          least ag G ε τ ((Relay.move z next).tree u) ((Relay.move z next).res u r) =
        riskOf ag G ε T ⟨z, a⟩ ∧ w.Attains T τ u r

/-- **Along the moves that carry out an act the least likelihood rises by at most the sum of their
risks**, and by the sum exactly if each act takes its greatest risk in this scenario.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidablePred ε]`:
  equality in `I` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `w`: a way through the move
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`, `τ`: as in `least`
* `T`: the whole tree of the members (implicit)
* `A`: the acts of the player (implicit)
* `m`, `b`: how the acts are carried out, and the act of the player (implicit), `w`: the way
* `hG`: the moves are the group's
* `u`, `r`: what follows each act of the player, and a resolution of what is ambiguous there
* `hT`: the tree of the members' moves is a part of the whole tree

The result is the pair of the inequality and the equivalence. -/
theorem Relay.Way.least_sub_le {T : GTree S O K} (τ : Responsibility.Profile S) {A : Type}
    {m : Relay S A} {b : A} (w : Relay.Way m b) (hG : ∀ y, m.Has y → ag y ∈ G)
    (u : A → GTree S O K) (r : ∀ b, Res (u b)) (hT : Under (m.tree u) T) :
    least ag G ε τ (u b) (r b) - least ag G ε τ (m.tree u) (m.res u r) ≤
        (w.acts.map (riskOf ag G ε T)).sum ∧
      (least ag G ε τ (u b) (r b) - least ag G ε τ (m.tree u) (m.res u r) =
        (w.acts.map (riskOf ag G ε T)).sum ↔ w.Attains ag G ε T τ u r) := by
  induction w with
  | done b => exact ⟨(sub_self _).le, iff_of_true (sub_self _) trivial⟩
  | @move z next b a w ih =>
    obtain ⟨h1, h2⟩ := ih (fun y hy => hG y (Or.inr ⟨a, hy⟩))
      (.trans ⟨.cons (.dec a) .here, rfl⟩ hT)
    have h3 : least ag G ε τ ((next a).tree u) ((next a).res u r) -
        least ag G ε τ ((Relay.move z next).tree u) ((Relay.move z next).res u r) ≤
          riskOf ag G ε T ⟨z, a⟩ :=
      (least_sub_le_takes ag G ε (hG z (Or.inl rfl)) τ (fun a => (next a).tree u)
        ((Relay.move z next).res u r) a).1.trans
        (takes_le_riskOf ag G ε hT (x := ⟨z, a⟩) rfl τ ((Relay.move z next).res u r))
    have h4 := sub_add_sub_cancel (least ag G ε τ (u b) (r b))
      (least ag G ε τ ((next a).tree u) ((next a).res u r))
      (least ag G ε τ ((Relay.move z next).tree u) ((Relay.move z next).res u r))
    simp only [Relay.Way.acts, List.map_cons, List.sum_cons, Relay.Way.Attains]
    rw [← h4, ← h2]
    refine ⟨by linarith, fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2]⟩

end Risk

/-! ### The player and its members -/

section Compare

variable {S S' : Responsibility.Sig} {O O' K I I' : Type} [DecidableEq I] [DecidableEq I']
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] {c : ∀ y, Relay S (S'.Act y)}
  {ag : Responsibility.OwnerMap S I} {G : Responsibility.Group I}
  {ag' : Responsibility.OwnerMap S' I'} {C : Responsibility.Group I'}

omit [DecidableEq I] [DecidableEq I'] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- the condition on the plans holds in every part of the tree.

* `h`: `Entity.Under t T`
* `S`, `S'`, `O'`, `K`, `c`: the labels of the two models, the outcomes, the scalars and how the
  acts are carried out (implicit)
* `t`, `T`: a tree and the whole tree (implicit), `h`: the first is a part of the second
* `hc`: the members cover the plans in the whole tree

The result is that they do in the part. -/
theorem Covers.under {t T : GTree S' O' K} (hc : Covers c T) (h : Under t T) : Covers c t :=
  fun σ' =>
    let ⟨σ, hσ⟩ := hc σ'
    ⟨σ, fun y hy => hσ y (h.occ hy)⟩

/-- **In a scenario the members can reach the least likelihood that the player can reach**, if every
plan of the player is what some plans of its members amount to.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `h`, `hc`: `Entity.OwnersFit c ag G ag' C`; `Entity.Covers c t`
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`, `ag`, `G`, `ag'`, `C`: the labels, the outcomes, the
  scalars, the players, the owners and the groups of the two models (implicit)
* `c`: how the acts are carried out (implicit), `h`: the owners fit
* `g`, `ε`: the outcomes of the finer model and the undesired ones, a decidable set
* `τ`: the plans of the others in the finer model
* `t`, `r`: a tree of the coarser model (implicit) and a resolution, `hc`: the members cover the
  plans there

The result is the equation. -/
theorem least_carried (h : OwnersFit c ag G ag' C) (g : O' → O) (ε : Responsibility.Event O)
    [DecidablePred ε] (τ : Responsibility.Profile S) {t : GTree S' O' K} (hc : Covers c t)
    (r : Res t) : least ag G ε τ (carried c g t) (carriedRes c g t r) =
      least ag' C (fun o => ε (g o)) (planOf c τ) t r := by
  refine le_antisymm (Responsibility.le_pmin fun σ' => ?_) (Responsibility.le_pmin fun σ => ?_)
  · obtain ⟨σ, hσ⟩ := hc σ'
    exact (Responsibility.pmin_le _ σ).trans_eq ((like_carried h g ε σ τ t r).trans
      (Responsibility.like_congr_labels ag' C _ t (fun y hy => ⟨hσ y hy, rfl⟩) r))
  · exact (Responsibility.pmin_le _ (planOf c σ)).trans_eq (like_carried h g ε σ τ t r).symm

omit [DecidableEq I] [DecidableEq I'] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- what follows the members' moves on a way.

* `w`: a way through the move
* `S`, `O`, `K`, `S'`: the labels, the outcomes and the scalars (implicit)
* `A`: the acts of the player (implicit)
* `u`: what follows each act of the player
* `m`, `b`: how the acts are carried out, and the act of the player (implicit), `w`: the way
* `q`: the position after the act

The result is the equation of what follows the two positions. -/
theorem Relay.Way.subtree_path {A : Type} (u : A → GTree S O K) {m : Relay S A} {b : A}
    (w : Relay.Way m b) (q : Path (u b)) : (w.path u q).subtree = q.subtree := by
  induction w with
  | done b => rfl
  | move a w ih => exact ih q

omit [DecidableEq I] [DecidableEq I'] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- what follows a position in the tree of the members.

* `ways`: a way to carry out every act
* `t`: the second tree (implicit)
* `q`: a path in the tree
* `S`, `S'`, `O`, `O'`, `K`, `c`: as in `least_carried` (implicit)
* `g`: the outcomes of the finer model, `ways`: a way to carry out every act
* the unnamed arguments: a tree of the coarser model (implicit) and a position

The result is the equation: what follows for the members is the tree of the members for what
follows for the player. -/
theorem subtree_play (g : O' → O) (ways : ∀ y b, (c y).Way b) :
    ∀ {t : GTree S' O' K} (q : Path t), (play c g ways q).subtree = carried c g q.subtree
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision y t, .cons (.dec b) q =>
      ((ways y b).subtree_path (fun b => carried c g (t b)) (play c g ways q)).trans
        (subtree_play g ways q)
  | .ambiguity _ _, .cons (.amb _) q => subtree_play g ways q
  | .chance _ _ _, .cons (.chn _) q => subtree_play g ways q

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- the labels of the group's acts on a play are the group's and occur in the tree.

* `[DecidableEq I]`: equality in `I` can be decided
* `t`: the tree (implicit)
* `p`: a path in the tree (implicit)
* `x`: an element of `(y : S.Y) × S.Act y`
* `S`, `O`, `K`, `I`, `ag`, `G`: the labels, the outcomes, the scalars, the players, the owners and
  the group (implicit)
* the unnamed arguments: a tree (implicit), a position (implicit) and an act on the way to it
  (implicit), with the membership

The result is the pair of the two facts. -/
theorem of_mem_gHist : ∀ {t : GTree S O K} {p : Path t} {x : Σ y : S.Y, S.Act y},
    x ∈ p.gHist ag G → ag x.1 ∈ G ∧ Responsibility.Occ x.1 t
  | .decision y t, .cons (.dec a) p, x, hx => by
      rcases List.mem_append.1 hx with h | h
      · by_cases hy : ag y ∈ G
        · rw [ite_eq_left hy] at h
          obtain rfl := List.mem_singleton.1 h
          exact ⟨hy, .here, rfl⟩
        · rw [ite_eq_right hy] at h
          cases h
      · obtain ⟨h1, q, hq⟩ := of_mem_gHist h
        exact ⟨h1, .cons (.dec a) q, hq⟩
  | .ambiguity _ _, .cons (.amb i) p, _, hx =>
      let ⟨h1, q, hq⟩ := of_mem_gHist (p := p) hx
      ⟨h1, .cons (.amb i) q, hq⟩
  | .chance _ _ _, .cons (.chn i) p, _, hx =>
      let ⟨h1, q, hq⟩ := of_mem_gHist (p := p) hx
      ⟨h1, .cons (.chn i) q, hq⟩
  | .outcome _, .here, _, hx => nomatch hx
  | .decision _ _, .here, _, hx => nomatch hx
  | .ambiguity _ _, .here, _, hx => nomatch hx
  | .chance _ _ _, .here, _, hx => nomatch hx

/-- **One scenario for all**: there are a node with the label of the player's act and a scenario in
which each of the members' acts that carry it out takes its greatest risk.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[DecidablePred ε]`: equality in `I` can be
  decided; `K` is a field; `K` is linearly ordered; it can be decided whether `ε` holds
* `S`, `S'`, `O`, `O'`, `K`, `I`: as in `least_carried` (implicit)
* `c`, `g`: how the acts are carried out, and the outcomes of the finer model
* `ag`, `G`, `ε`: the owners, the group and the undesired outcomes in the finer model
* `ways`: a way to carry out every act
* `T`: the tree of the player
* `x`: the act, with its label

The result is a proposition. -/
def OneScenario (c : ∀ y, Relay S (S'.Act y)) (g : O' → O) (ag : Responsibility.OwnerMap S I)
    (G : Responsibility.Group I) (ε : Responsibility.Event O) [DecidablePred ε]
    (ways : ∀ y b, (c y).Way b) (T : GTree S' O' K) (x : Σ y : S'.Y, S'.Act y) : Prop :=
  ∃ (t : S'.Act x.1 → GTree S' O' K) (_ : Under (.decision x.1 t) T)
    (τ : Responsibility.Profile S) (r : ∀ b, Res (t b)),
    (ways x.1 x.2).Attains ag G ε (carried c g T) τ (fun b => carried c g (t b))
      fun b => carriedRes c g (t b) (r b)

/-- **The risk of an act of the player is at most the sum of the risks of the acts that carry it
out**, and the two are equal exactly if one scenario shows the greatest risk of each of them.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `hc`: the members cover the plans in the whole tree
* `hT`, `hx`, `ho`: `T.WF`; `ag' x.fst ∈ C`; `Responsibility.Occ x.fst T`
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`, `c`, `ag`, `G`, `ag'`, `C`, `h`, `g`, `ε`: as in
  `least_carried`
* `ways`: a way to carry out every act
* `T`: the tree of the player (implicit), `hc`: the members cover its plans, `hT`: well formed
* `x`: the act (implicit), `hx`: it is the group's, `ho`: its label occurs

The result is the pair of the inequality and the equivalence. -/
theorem riskOf_le (h : OwnersFit c ag G ag' C) (g : O' → O) (ε : Responsibility.Event O)
    [DecidablePred ε] (ways : ∀ y b, (c y).Way b) {T : GTree S' O' K} (hc : Covers c T)
    (hT : T.WF) {x : Σ y : S'.Y, S'.Act y} (hx : ag' x.1 ∈ C)
    (ho : Responsibility.Occ x.1 T) :
    riskOf ag' C (fun o => ε (g o)) T x ≤
        ((ways x.1 x.2).acts.map (riskOf ag G ε (carried c g T))).sum ∧
      (riskOf ag' C (fun o => ε (g o)) T x =
          ((ways x.1 x.2).acts.map (riskOf ag G ε (carried c g T))).sum ↔
        OneScenario c g ag G ε ways T x) := by
  have key : ∀ (t : S'.Act x.1 → GTree S' O' K) (_ : Under (.decision x.1 t) T)
      (τ : Responsibility.Profile S) (r : ∀ b, Res (t b)),
      takes ag' C (fun o => ε (g o)) (planOf c τ) (.decision x.1 t) r x =
        least ag G ε τ (carried c g (t x.2)) (carriedRes c g (t x.2) (r x.2)) -
          least ag G ε τ (carried c g (.decision x.1 t)) (carriedRes c g (.decision x.1 t) r) :=
    fun t ht τ r => by
      have hw : (GTree.decision x.1 t).WF := by
        obtain ⟨q, hq⟩ := ht
        exact hq ▸ hT.subtree q
      have e := (least_sub_le_takes ag' C (fun o => ε (g o)) hx (planOf c τ) t r x.2).2 fun h' =>
        (Responsibility.occ_iff_countLabel_ne_zero _ _).1 h' (hw.countLabel_child x.2)
      exact e.symm.trans (congrArg₂ (· - ·)
        (least_carried h g ε τ (hc.under (.trans ⟨.cons (.dec x.2) .here, rfl⟩ ht)) (r x.2)).symm
        (least_carried h g ε τ (hc.under ht) r).symm)
  have hu : ∀ (t : S'.Act x.1 → GTree S' O' K), Under (.decision x.1 t) T →
      Under (carried c g (.decision x.1 t)) (carried c g T) := fun t ⟨q, hq⟩ =>
    ⟨play c g ways q, by rw [subtree_play, hq]⟩
  have hw : ∀ (t : S'.Act x.1 → GTree S' O' K) (_ : Under (.decision x.1 t) T)
      (τ : Responsibility.Profile S) (r : ∀ b, Res (t b)), _ := fun t ht τ r =>
    (ways x.1 x.2).least_sub_le ag G ε τ (fun z hz => (h _ z hz).2 hx)
      (fun b => carried c g (t b)) (fun b => carriedRes c g (t b) (r b)) (hu t ht)
  obtain ⟨s, hs, hl, τ', r, hr⟩ := exists_takes ag' C (fun o => ε (g o)) ho
  obtain ⟨τ, hτ⟩ := hc τ'
  obtain ⟨t, rfl⟩ : ∃ t, s = .decision x.1 t := by
    cases s with
    | decision y t =>
      obtain rfl := Option.some.inj hl
      exact ⟨t, rfl⟩
    | outcome o => cases hl
    | ambiguity ι t => cases hl
    | chance ι p t => cases hl
  replace hr : riskOf ag' C (fun o => ε (g o)) T x =
      takes ag' C (fun o => ε (g o)) (planOf c τ) (.decision x.1 t) r x :=
    hr.trans (takes_congr ag' C _ (fun y hy => (hτ y (hs.occ hy)).symm) r x)
  have hle : riskOf ag' C (fun o => ε (g o)) T x ≤
      ((ways x.1 x.2).acts.map (riskOf ag G ε (carried c g T))).sum :=
    (hr.trans (key t hs τ r)).trans_le (hw t hs τ r).1
  refine ⟨hle, fun he => ⟨t, hs, τ, r, (hw t hs τ r).2.1
    ((hr.trans (key t hs τ r)).symm.trans he)⟩, fun ⟨t', ht', τ₁, r₁, ha⟩ => le_antisymm hle ?_⟩
  exact ((key t' ht' τ₁ r₁).trans ((hw t' ht' τ₁ r₁).2.2 ha)).symm.trans_le
    (takes_le_riskOf ag' C _ ht' rfl _ _)

omit [IsStrictOrderedRing K] in
/-- a sum of smaller terms, each in place of several.

* `α`, `β`: the points, the points of the lists (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsOrderedAddMonoid K]`: `K` is a field; `K` is linearly ordered;
  sums in `K` respect the order
* `h`: `∀ x ∈ l, F x ≤ (List.map k (f x)).sum`
* `K`: the scalars (implicit), `α`, `β`: the indices (implicit)
* `F`, `f`, `k`: the smaller terms, what stands for each of them, and the terms there
* `l`: a list of indices, `h`: each smaller term is at most the sum of what stands for it

The result is the inequality of the sums, with the condition for equality. -/
theorem sum_le_flatMap [IsOrderedAddMonoid K] {α β : Type} (F : α → K) (f : α → List β)
    (k : β → K) (l : List α) (h : ∀ x ∈ l, F x ≤ ((f x).map k).sum) :
    (l.map F).sum ≤ ((l.flatMap f).map k).sum ∧
      ((l.map F).sum = ((l.flatMap f).map k).sum ↔ ∀ x ∈ l, F x = ((f x).map k).sum) := by
  induction l with
  | nil => exact ⟨le_rfl, iff_of_true rfl fun _ hx => nomatch hx⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h3 := h a List.mem_cons_self
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.forall_mem_cons]
    rw [← h2]
    exact ⟨add_le_add h3 h1, add_eq_add_iff_eq_and_eq h3 h1⟩

/-- **Variant 3: the degree of the player is at most the group degree of its members**, for every
tree, any number of moves in place of one and any number of members, if every plan of the player is
what some plans of its members amount to.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `hc`: the members cover the plans in the whole tree
* `hT`: `T.WF`
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`, `c`, `ag`, `G`, `ag'`, `C`, `h`, `g`, `ε`: as in
  `least_carried`
* `ways`: a way to carry out every act: on the play of the members the acts are carried out so
* `T`: the tree of the player (implicit), `hc`: the members cover its plans, `hT`: well formed
* `q`: a play of the player, or another position

The result is the inequality of the backward degrees. -/
theorem degree_carried_le (h : OwnersFit c ag G ag' C) (g : O' → O) (ε : Responsibility.Event O)
    [DecidablePred ε] (ways : ∀ y b, (c y).Way b) {T : GTree S' O' K} (hc : Covers c T)
    (hT : T.WF) (q : Path T) :
    (Responsibility.odquws (Responsibility.ownerInfos K)).Rb S' ag' T (fun o => ε (g o)) C q ≤
      (Responsibility.odquws (Responsibility.ownerInfos K)).Rb S ag (carried c g T) ε G
        (play c g ways q) := by
  rw [degree_eq_sum, degree_eq_sum, gHist_play h]
  exact (sum_le_flatMap _ _ _ _ fun x hx =>
    (riskOf_le h g ε ways hc hT (of_mem_gHist hx).1 (of_mem_gHist hx).2).1).1

/-- **Variant 3: when the two degrees are equal**: exactly if for every act of the player on the
play one node and one scenario show the greatest risk of each of the members' acts that carry it
out.

* `[DecidableEq I]`, `[DecidableEq I']`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[DecidablePred ε]`: equality in `I` can be decided; equality in `I'` can be decided; `K` is a
  field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it can be
  decided whether `ε` holds
* `S`, `S'`, `O`, `O'`, `K`, `I`, `I'`, `c`, `ag`, `G`, `ag'`, `C`, `h`, `g`, `ε`, `ways`, `T`,
  `hc`, `hT`, `q`: as in `degree_carried_le`

The result is the equivalence, for the backward degrees. -/
theorem degree_carried_eq_iff (h : OwnersFit c ag G ag' C) (g : O' → O) (ε : Responsibility.Event O)
    [DecidablePred ε] (ways : ∀ y b, (c y).Way b) {T : GTree S' O' K} (hc : Covers c T)
    (hT : T.WF) (q : Path T) :
    (Responsibility.odquws (Responsibility.ownerInfos K)).Rb S' ag' T (fun o => ε (g o)) C q =
        (Responsibility.odquws (Responsibility.ownerInfos K)).Rb S ag (carried c g T) ε G
          (play c g ways q) ↔
      ∀ x ∈ q.gHist ag' C, OneScenario c g ag G ε ways T x := by
  rw [degree_eq_sum, degree_eq_sum, gHist_play h]
  rw [(sum_le_flatMap _ _ _ _ fun x hx =>
    (riskOf_le h g ε ways hc hT (of_mem_gHist hx).1 (of_mem_gHist hx).2).1).2]
  exact forall₂_congr fun x hx =>
    (riskOf_le h g ε ways hc hT (of_mem_gHist hx).1 (of_mem_gHist hx).2).2

end Compare

end Entity

end SafeAgents
