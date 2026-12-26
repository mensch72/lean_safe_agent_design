import Trial.Rules.ProposalStrict

/-!
# The tree of a play is well formed (trial)

The theorems of the responsibility library ask for well-formed trees (`GTree.WF`): the weights at a
chance node are not negative and sum up to 1, and no information set occurs twice on one way.

**`Proposal.robotTree_wf`**: the decision tree of a play of the proposed rule
(`Trial/Rules/ProposalTree.lean`) is well formed, from every start state. No information set occurs
twice, since the information sets are the states and the rank of the state falls in every round. So
the theorems of the library on the variants 0 to 4 hold for the degrees in
`Trial/Rules/ProposalDegree.lean` and `Trial/Rules/ProposalStrict.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (GTree positionsWithLabel countLabel_eq_zero_iff Ix
  positionsWithLabel_decision_eq_nil)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable [DecidableEq St] [Fintype St] {D : Proposal n St Ar Ah Γ Θ}

/-- a label that occurs in no tree from a possible next state does not occur after the action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu
* `T`: the tree from each state on
* `y`, `h`: a state that is no label of the trees from the possible next states

The result: `y` is no label of the tree after the action. -/
theorem drawTree_labels (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {T : St → GTree D.playSig St ℝ} {y : D.playSig.Y}
    (h : ∀ q ∈ D.nextList s a, positionsWithLabel y (T q.1) = []) :
    positionsWithLabel y (D.drawTree T s a) = [] := by
  refine List.flatMap_eq_nil_iff.2 fun j _ => List.map_eq_nil_iff.2 ?_
  exact (forall_place (nextList_ne_nil hD hs ha) (P := fun o =>
    positionsWithLabel y ((o.map fun q => T q.1).getD (.outcome s)) = [])).2 h j

/-- **The labels fall**: in the tree from a state on, only states of at most its rank are labels.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `N`, `s`, `h`: a bound of the number of choices that is at least the rank of the start state
* `y`, `hy`: a state of higher rank

The result: `y` is no label of the tree. -/
theorem robotTree_labels (hD : D.Ok) (y : D.playSig.Y) : ∀ (N : ℕ) (s : St), D.model.rank s ≤ N →
    D.model.rank s < D.model.rank y → positionsWithLabel y (D.robotTree N s) = [] := by
  intro N
  induction N with
  | zero => exact fun s _ _ => rfl
  | succ N ih =>
    intro s h hy
    cases hs : D.model.terminal s with
    | true =>
      rw [robotTree_end _ hs]
      rfl
    | false =>
      rw [robotTree_go N hs]
      refine positionsWithLabel_decision_eq_nil.2 ⟨fun e => ?_, fun i => ?_⟩
      · rw [show s = y from e] at hy
        exact lt_irrefl _ hy
      · refine (forall_place (hD.wf.form.robotMenu_ok s hs).1 (P := fun o => positionsWithLabel y
          ((o.map fun a => D.drawTree (D.robotTree N) s a).getD (.outcome s)) = [])).2
            (fun a ha => drawTree_labels hD hs ha fun q hq => ih q.1 ?_ ?_) i <;>
        · have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha (mem_nextList hq).1
          omega

/-- the chance node after an action is well formed.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu
* `T`, `h`: the tree from each state on, which is well formed at the possible next states

The result is `GTree.WF`. -/
theorem drawTree_wf (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {T : St → GTree D.playSig St ℝ}
    (h : ∀ q ∈ D.nextList s a, (T q.1).WF) : (D.drawTree T s a).WF := by
  have hp := nextLaw_isProb hD hs ha
  have hn := nextList_ne_nil hD hs ha
  refine GTree.wf_chance_iff.2 ⟨?_, ?_, ?_⟩
  · exact (forall_place hn (P := fun o => 0 ≤ (o.map Prod.snd).getD 0)).2 fun q hq =>
      hp.1 q (mem_nextList hq).2
  · refine (congrArg List.sum (finRange_map_get (D.nextList s a) hn fun o =>
      (o.map Prod.snd).getD 0)).trans ?_
    have h1 := after_nextList (D := D) (fun _ => 1) s a
    simp only [mul_one] at h1
    refine h1.symm.trans ?_
    rw [after, FinDist.domQB_expect_const, hp.2, one_smul]
  · exact (forall_place hn (P := fun o =>
      ((o.map fun q : St × ℝ => T q.1).getD (.outcome s)).WF)).2 h

/-- **The tree of a play is well formed.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `N`, `s`, `h`: a bound of the number of choices that is at least the rank of the start state

The result is `GTree.WF`. -/
theorem robotTree_wf (hD : D.Ok) : ∀ (N : ℕ) (s : St), D.model.rank s ≤ N →
    (D.robotTree N s).WF := by
  intro N
  induction N with
  | zero => exact fun s _ => rfl
  | succ N ih =>
    intro s h
    cases hs : D.model.terminal s with
    | true =>
      rw [robotTree_end _ hs]
      rfl
    | false =>
      have hm := (hD.wf.form.robotMenu_ok s hs).1
      have lt : ∀ a ∈ D.model.robotMenu s, ∀ q ∈ D.nextList s a,
          D.model.rank q.1 < D.model.rank s := fun a ha q hq =>
        nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha (mem_nextList hq).1
      rw [robotTree_go N hs]
      refine GTree.wf_decision_iff.2 ⟨fun i => countLabel_eq_zero_iff.2 ?_, ?_⟩
      · refine (forall_place hm (P := fun o => positionsWithLabel s
          ((o.map fun a => D.drawTree (D.robotTree N) s a).getD (.outcome s)) = [])).2
            (fun a ha => drawTree_labels hD hs ha fun q hq => ?_) i
        have := lt a ha q hq
        exact robotTree_labels hD s N q.1 (by omega) this
      · refine (forall_place hm (P := fun o =>
          ((o.map fun a => D.drawTree (D.robotTree N) s a).getD (.outcome s)).WF)).2
            fun a ha => drawTree_wf hD hs ha fun q hq => ih q.1 ?_
        have := lt a ha q hq
        omega

end Proposal

end SafeAgents.Constrained
