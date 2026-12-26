import Trial.Rules.ProposalDegreeAux

/-!
# The nodes of the tree of a play (trial)

Preparations for `Trial/Rules/ProposalDegree.lean`, which shows that the sum of the contributions to
harm over a play is a backward degree of responsibility. This file describes the nodes of
`Proposal.robotTree` and the likelihood of harm at them.

* `Proposal.OfPlay`, `Proposal.IsChoice`: which trees hang at the nodes, and which steps are
  decisions for which action. Both are devices of the proof.
* `Proposal.step_cases`, `Proposal.OfPlay.subtree`: every node is of this kind.
* `Proposal.like_label`: the likelihood of harm at a decision node reads its state only.
* `Proposal.gammaT_nodes`: the guaranteed likelihood of harm at the nodes is `leastHarm`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (GTree Path Step Res OwnerMap like pmin_congr gammaT)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- a node with a label that the group owns is a decision of the group.

* `[DecidableEq I]`: equality in `I` can be decided
* `S`, `O`, `I`: a signature, the outcomes and the agents (implicit)
* `ag`, `G`: the owners of the information sets, and a group
* `t`: a tree
* `y`, `h`, `hy`: the label of its root, which the group owns

The result is that the root is a decision of the group. -/
theorem isGdec_of_label {S : Responsibility.Sig} {O I : Type} [DecidableEq I] {ag : OwnerMap S I}
    {G : Responsibility.Group I} {t : GTree S O ℝ} {y : S.Y} (h : t.label? = some y)
    (hy : ag y ∈ G) : t.isGdec ag G = true := by
  cases t with
  | decision z child =>
    obtain rfl : z = y := Option.some.inj h
    exact decide_eq_true hy
  | outcome o => exact absurd (show none = some y from h).symm (Option.some_ne_none y)
  | ambiguity ι child => exact absurd (show none = some y from h).symm (Option.some_ne_none y)
  | chance ι w child => exact absurd (show none = some y from h).symm (Option.some_ne_none y)

/-- a node without a label is no decision of the group.

* `[DecidableEq I]`: equality in `I` can be decided
* `S`, `O`, `I`: a signature, the outcomes and the agents (implicit)
* `ag`, `G`: the owners of the information sets, and a group
* `t`, `h`: a tree whose root has no label

The result is that the root is not a decision of the group. -/
theorem isGdec_of_none {S : Responsibility.Sig} {O I : Type} [DecidableEq I] {ag : OwnerMap S I}
    {G : Responsibility.Group I} {t : GTree S O ℝ} (h : t.label? = none) :
    t.isGdec ag G = false := by
  cases t with
  | decision z child => exact absurd (show some z = none from h) (Option.some_ne_none z)
  | outcome o => rfl
  | ambiguity ι child => rfl
  | chance ι w child => rfl

namespace Proposal

variable [DecidableEq St] [Fintype St]

/-! ### The nodes of the tree -/

/-- **The trees that hang at the nodes of the tree of a play.** A device of the proof.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data
* the tree

The result is a proposition. -/
inductive OfPlay (D : Proposal n St Ar Ah Γ Θ) : GTree D.playSig St ℝ → Prop
  /-- the play has ended

  * `s`: the end state -/
  | ended (s : St) : OfPlay D (.outcome s)
  /-- the robot decides

  * `N`, `s`, `hs`, `h`: a state that is not terminal, and a bound of its rank -/
  | choice (N : ℕ) (s : St) (hs : D.model.terminal s = false) (h : D.model.rank s ≤ N + 1) :
      OfPlay D (D.robotTree (N + 1) s)
  /-- the next state is drawn

  * `N`, `s`, `hs`, `h`: a state that is not terminal, and a bound of its rank
  * `a`, `ha`: the action that was taken there -/
  | draw (N : ℕ) (s : St) (a : Ar) (hs : D.model.terminal s = false)
      (ha : a ∈ D.model.robotMenu s) (h : D.model.rank s ≤ N + 1) :
      OfPlay D (D.drawTree (D.robotTree N) s a)

/-- **A step is the decision for an action at a state.** A device of the proof.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data
* `t`, `st`: the tree (implicit) and the step
* `s`, `i`, `a`: the state, the place in the menu, and the action there

The result is a proposition. -/
structure IsChoice (D : Proposal n St Ar Ah Γ Θ) {t : GTree D.playSig St ℝ} (st : Step t)
    (s : D.playSig.Y) (i : D.playSig.Act s) (a : Ar) : Prop where
  /-- the state is not terminal -/
  go : D.model.terminal s = false
  /-- the action stands at this place -/
  get : (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]? = some a
  /-- the root of the tree is the decision at this state -/
  label : t.label? = some s
  /-- the step takes this place -/
  act : st.actAt = some ⟨s, i⟩
  /-- the step leads to the chance node after the action -/
  target : ∃ N, D.model.rank s ≤ N + 1 ∧ st.target = D.drawTree (D.robotTree N) s a

variable {D : Proposal n St Ar Ah Γ Θ}

/-- the tree of a play is one of these trees.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `N`, `s`, `h`: a bound of the number of choices that is at least the rank of the state

The result is `OfPlay`. -/
theorem ofPlay_tree (hD : D.Ok) {N : ℕ} {s : St} (h : D.model.rank s ≤ N) :
    OfPlay D (D.robotTree N s) := by
  cases hs : D.model.terminal s with
  | true =>
    rw [robotTree_end N hs]
    exact .ended s
  | false =>
    cases N with
    | zero => exact absurd (terminal_of_rank hD h) (by rw [hs]; exact Bool.false_ne_true)
    | succ N => exact .choice N s hs h

/-- the step to a place in the menu is a decision.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data (implicit)
* `N`, `s`, `hs`, `h`: a state that is not terminal, and a bound of its rank
* `i`, `a`, `ha`: a place of the menu and the action there

The result is that some step of the tree at this state is the decision for the action. -/
theorem exists_dec {N : ℕ} {s : D.playSig.Y} (hs : D.model.terminal s = false)
    (h : D.model.rank s ≤ N + 1) (i : D.playSig.Act s) {a : Ar}
    (ha : (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]? = some a) :
    ∃ st : Step (D.robotTree (N + 1) s), IsChoice D st s i a := by
  rw [robotTree_go N hs]
  refine ⟨.dec i, hs, ha, rfl, rfl, N, h, ?_⟩
  show ((D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]?.map _).getD _ = _
  rw [ha]
  rfl

/-- **Every step is a decision or a draw**, and it leads to one of these trees again.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `t`, `ht`, `st`: a tree at a node of the tree of a play, and a step in it

The result is both facts. -/
theorem step_cases (hD : D.Ok) {t : GTree D.playSig St ℝ} (ht : OfPlay D t) (st : Step t) :
    OfPlay D st.target ∧ ((t.label? = none ∧ st.actAt = none) ∨ ∃ s i a, IsChoice D st s i a) := by
  cases ht with
  | ended s => cases st
  | choice N s hs h =>
    have key : ∀ st : Step (D.robotTree (N + 1) s), ∃ i a, IsChoice D st s i a := by
      rw [robotTree_go N hs]
      intro st
      cases st with
      | dec i =>
        obtain ⟨a, ha⟩ := menu_get hD hs i
        refine ⟨i, a, hs, ha, rfl, rfl, N, h, ?_⟩
        show ((D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]?.map
          _).getD _ = _
        rw [ha]
        rfl
    obtain ⟨i, a, hc⟩ := key st
    obtain ⟨M, hM, e⟩ := hc.target
    exact ⟨e ▸ .draw M s a hs (List.mem_of_getElem? hc.get) hM, .inr ⟨s, i, a, hc⟩⟩
  | draw N s a hs ha h =>
    have key : ∀ (ι : Responsibility.Ix) (w : ι.T → ℝ) (child : ι.T → GTree D.playSig St ℝ)
        (st : Step (.chance ι w child)), (∃ j, st.target = child j) ∧ st.actAt = none := by
      intro ι w child st
      cases st with
      | chn j => exact ⟨⟨j, rfl⟩, rfl⟩
    have get : ∀ o : Option (St × ℝ), (∀ q, o = some q → q ∈ D.nextList s a) →
        OfPlay D ((o.map fun q => D.robotTree N q.1).getD (.outcome s)) := fun o ho => by
      cases o with
      | none => exact .ended s
      | some q =>
        have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha (mem_nextList (ho q rfl)).1
        exact ofPlay_tree hD (by omega)
    obtain ⟨⟨j, e⟩, e'⟩ := key _ _ _ st
    exact ⟨e ▸ get _ fun q hq => List.mem_of_getElem? hq, .inl ⟨rfl, e'⟩⟩

/-- the trees at the nodes below are of the same kind.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `t`, `h`, `p`: a tree at a node of the tree of a play, and a way in it

The result is `OfPlay`. -/
theorem OfPlay.subtree (hD : D.Ok) {t : GTree D.playSig St ℝ} (h : OfPlay D t) (p : Path t) :
    OfPlay D p.subtree := by
  induction p with
  | here => exact h
  | cons st p ih => exact ih (step_cases hD h st).1

/-- every action of the menu has its step at a decision node.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `t`, `ht`, `s`, `hl`: a tree at a node of the tree of a play that starts with the decision at
  `s`
* `a`, `ha`: an action of the menu

The result is a step that is the decision for this action. -/
theorem exists_choice {t : GTree D.playSig St ℝ} (ht : OfPlay D t) {s : D.playSig.Y}
    (hl : t.label? = some s) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    ∃ st : Step t, ∃ i, IsChoice D st s i a := by
  cases ht with
  | ended s' => exact absurd (show none = some s from hl).symm (Option.some_ne_none s)
  | choice N s' hs h =>
    have e : (D.robotTree (N + 1) s').label? = some s' := by
      rw [robotTree_go N hs]
      rfl
    obtain rfl : s' = s := Option.some.inj (e.symm.trans hl)
    obtain ⟨k, hk, e'⟩ := List.getElem_of_mem ha
    obtain ⟨st, hst⟩ := exists_dec hs h (a := a)
      (⟨k, by omega⟩ : Fin ((D.model.robotMenu s').length - 1 + 1)) (by
        show (D.model.robotMenu s')[k]? = some a
        rw [List.getElem?_eq_getElem hk, e'])
    exact ⟨st, _, hst⟩
  | draw N s' a hs ha h => exact absurd (show none = some s from hl).symm (Option.some_ne_none s)

/-! ### The likelihoods at the nodes -/

variable {I : Type} [DecidableEq I] {ag : OwnerMap D.playSig I} {G : Responsibility.Group I}

/-- the likelihood of harm at a decision node reads its state only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`: the data and their laws
* `ag`, `G`, `hG`: the owners of the information sets, and a group that owns all of them
* `t`, `ht`, `s`, `hl`: a tree at a node of the tree of a play that starts with the decision at `s`
* `σ`, `τ`, `r`: the strategies of the group and of the others, and a resolution of the ambiguity

The result is the probability of harm in the model. -/
theorem like_label (hD : D.Ok) (hG : ∀ y, ag y ∈ G) {t : GTree D.playSig St ℝ} (ht : OfPlay D t)
    {s : D.playSig.Y} (hl : t.label? = some s) (σ τ : Responsibility.Profile D.playSig)
    (r : Res t) : like ag G D.harmEvent σ τ t r = D.harmChance (D.strategyPolicy σ) s := by
  cases ht with
  | ended s' => exact absurd (show none = some s from hl).symm (Option.some_ne_none s)
  | choice N s' hs h =>
    have e : (D.robotTree (N + 1) s').label? = some s' := by
      rw [robotTree_go N hs]
      rfl
    obtain rfl : s' = s := Option.some.inj (e.symm.trans hl)
    exact like_tree hD hG σ τ (N + 1) s' h r
  | draw N s' a hs ha h => exact absurd (show none = some s from hl).symm (Option.some_ne_none s)

/-- the guaranteed likelihood of harm at a decision node, and at the chance node after an action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`, `ag`, `G`, `hG`, `t`, `ht`, `s`, `hl`: as in `like_label`
* `N`, `a`, `hs`, `h`, `ha`: a bound of the rank of the state, which is not terminal, and an action

The result is `V(s)` and `E[V(s')|s,a]`, with `V = D.leastHarm`. -/
theorem gammaT_nodes (hD : D.Ok) (hG : ∀ y, ag y ∈ G) {t : GTree D.playSig St ℝ}
    (ht : OfPlay D t) {s : D.playSig.Y} (hl : t.label? = some s) {N : ℕ} {a : Ar}
    (hs : D.model.terminal s = false) (h : D.model.rank s ≤ N + 1)
    (ha : a ∈ D.model.robotMenu s) : gammaT ag G D.harmEvent t = D.leastHarm s ∧
      gammaT ag G D.harmEvent (D.drawTree (D.robotTree N) s a) = D.after D.leastHarm s a := by
  refine ⟨(pmin_congr fun σ => min_const fun τ r => like_label hD hG ht hl σ τ r).trans
    (pmin_strategy hD s), (pmin_congr fun σ => min_const fun τ r => like_draw hD hs ha
      (fun q hq r => like_tree hD hG σ τ N q.1 ?_ r) r).trans (pmin_after hD hs ha)⟩
  have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha (mem_nextList hq).1
  omega

end Proposal

end SafeAgents.Constrained
