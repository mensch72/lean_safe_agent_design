import Trial.Rules.VersionsSeenDegree

/-!
# An example: the risk grows from 0 to 1 if people see the action

The robot greets a person or keeps silent. Then the person locks the medicine cupboard or leaves it
open, and harm occurs if it stays open. Where things lead does not depend on the greeting.

* **`greet_unseen`**: if the person decides without having noticed whether the robot greets, the
  risk (variant 3 of the degree of responsibility) of either action is 0. However the person is
  going to act, the other action of the robot would have changed nothing.
* **`greet_seen`**: if the person notices it first, the risk of either action is 1. A fixed way to
  answer is now ‘I leave the cupboard open if, and only if, the robot does this’, and measured by it
  the other action would have prevented the harm.
* **`greet_degree`**: the same as degrees of responsibility in the two trees, 0 and 1.

The contributions in variants 1 and 2 are the same in the two versions
(`Trial/Rules/VersionsSeenDegree.lean`).
-/

namespace SafeAgents.Constrained

open Responsibility (Path OwnerMap InfoModel Rb_odquws lmin lmax)

namespace Proposal

/-! ### A way with one choice -/

/-- **From a state before the end there is a way with one choice of the robot**, for each action of
its menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: finitely many states, which can be told apart
* `D`, `could`: the data and what the humans may do (implicit)
* `N`: a bound of the number of rounds after the first one
* `s`, `hs`, `a`, `ha`: a state before the end and an action of its menu (`s` and `a` implicit)

The result is a node of the tree, right after the robot's decision. -/
theorem exists_first {n : ℕ} {St Ar Ah Γ Θ : Type} [DecidableEq St] [Fintype St]
    {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)} (N : ℕ) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    ∃ p : Path (D.peopleTree could (N + 1) s), D.moves could p = [(s, a)] := by
  rw [peopleTree_go N hs]
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  have hl : i < (D.model.robotMenu s).length - 1 + 1 := by
    have h := (List.getElem?_eq_some_iff.1 hi).1
    omega
  refine ⟨.cons (.dec (⟨i, hl⟩ : Fin ((D.model.robotMenu s).length - 1 + 1))) .here, ?_⟩
  show List.filterMap _ [_] = _
  refine List.filterMap_cons_some ?_
  show (D.model.robotMenu s)[i]?.map _ = _
  rw [hi]
  rfl

end Proposal

/-! ### The data -/

/-- **The states**: before the greeting, and after the person has acted. -/
inductive GreetSt : Type
  /-- the robot and the person have not acted yet -/
  | before
  /-- the person has acted
  * `isOpen`: whether the cupboard is open -/
  | after (isOpen : Bool)
  deriving DecidableEq, Fintype

/-- **The model**: the robot greets (`true`) or keeps silent (`false`); the person leaves the
cupboard open (`true`) or locks it (`false`). The next state reads only what the person does. -/
noncomputable def greetModel : RoundModel 1 GreetSt Bool Bool Unit ℝ where
  terminal
    | .before => false
    | .after _ => true
  robotMenu _ := [true, false]
  humanMenu _ _ := [true, false]
  trans _ _ as := FinDist.pure (.after (as.headD false))
  rank
    | .before => 1
    | .after _ => 0
  goals _ := [()]
  target _ _ := true
  cond _ _ _ := FinDist.pure [false]
  joint _ := FinDist.pure [false]
  weight := FinDist.pure .before

/-- **The data**: harm occurs if the cupboard stays open. The robot has nothing to gain. -/
noncomputable def greetData : Proposal 1 GreetSt Bool Bool Unit Unit where
  model := greetModel
  who := [0]
  belief _ := FinDist.pure ()
  given _ _ := FinDist.pure [false]
  gain _ _ := 0
  discount := 1
  principal := 0
  goal _ := ()
  enough _ := 0
  patience := 1
  overseer := 0
  cells := []
  harmful
    | .before => false
    | .after e => e

/-- **What the person may do**: leave the cupboard open, or lock it. The argument is the state. -/
def greetCould (_ : GreetSt) : List (List Bool) := [[true], [false]]

/-- An action of the person is a joint action.

* `s`, `b`: the state and the action

The result is that the list with this one entry is a joint action. -/
theorem greet_joint (s : GreetSt) (b : Bool) : greetModel.toRoundForm.JointAction s [b] :=
  ⟨rfl, le_rfl, fun _ c hc => by
    show c ∈ [true, false]
    cases c <;> simp⟩

/-- **The data obey their laws.** The result is `Ok`. -/
theorem greet_ok : greetData.Ok := by
  have hj : ∀ s : GreetSt, (FinDist.pure [false] : FinDist ℝ (List Bool)).IsProb ∧
      ∀ as, (FinDist.pure [false] : FinDist ℝ (List Bool)).Charges as →
        greetModel.toRoundForm.JointAction s as := fun s =>
    ⟨FinDist.isProb_pure _, fun as h => by
      obtain rfl : as = [false] := FinDist.Charges.of_pure h
      exact greet_joint s false⟩
  have hn : [true, false] ≠ [] ∧ [true, false].Nodup := by decide
  exact {
    wf := {
      form := {
        robotMenu_ok := fun _ _ => hn
        humanMenu_ok := fun _ _ _ => hn
        trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
        rank_lt := fun s hs a _ as _ s' h => by
          obtain rfl : s' = .after (as.headD false) := FinDist.Charges.of_pure h
          cases s with
          | before => exact Nat.lt_succ_self 0
          | after e => cases hs }
      goals_nodup := fun _ => List.nodup_singleton _
      cond_joint := fun _ _ _ s _ => hj s
      joint_joint := fun s _ => hj s
      coverage := fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩ }
    nodup := List.nodup_singleton _
    ne_nil := List.cons_ne_nil _ _
    belief_prob := fun _ _ => FinDist.isProb_pure _
    given_joint := fun _ s _ => hj s
    mixture := fun s _ => by
      show (FinDist.pure [false] : FinDist ℝ (List Bool)).toFinsupp =
        ((FinDist.pure ()).bind fun _ => FinDist.pure [false]).toFinsupp
      rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, FinDist.toFinsupp_pure, Meas.pure_bind]
    goal_mem := fun _ _ => List.mem_singleton.2 rfl }

/-- What the person may do are joint actions. The result is `May`. -/
theorem greet_may : greetData.May greetCould where
  ne_nil _ _ := List.cons_ne_nil _ _
  joint s _ as h := by
    rcases List.mem_cons.1 h with rfl | h
    · exact greet_joint s true
    · obtain rfl := List.mem_singleton.1 h
      exact greet_joint s false

/-! ### The risk -/

/-- **If the person does not see the action, the risk of either action is 0.**

* `π`: a policy; it is not read
* `a`: the action

The result is an equation. -/
theorem greet_unseen (π : GreetSt → FinDist ℝ Bool) (a : Bool) :
    greetData.harmRisk greetCould π .before a = 0 := by
  have h : ∀ x ∈ greetData.Answers greetCould,
      greetData.harmWorst (fun s => [x s]) π .before a = 0 := fun x hx => by
    show greetData.afterWorst _ _ _ _ - _ = _
    rw [Proposal.worstHarm_step greet_ok (greet_may.single hx) rfl]
    -- the mean after an action does not depend on the action
    generalize he : greetData.afterWorst (fun s => [x s]) (greetData.worstHarm fun s => [x s])
      .before = f
    have hf : ∀ b c, f b = f c := fun b c => by rw [← he]; rfl
    show f a - min (f false) (f true) = 0
    rw [hf false a, hf true a, min_self, sub_self]
  refine (congrArg sSup (Set.Subset.antisymm (fun r hr => ?_) fun r hr => ?_)).trans
    (csSup_singleton (0 : ℝ))
  · obtain ⟨x, hx, rfl⟩ := hr
    exact h x hx
  · obtain ⟨x, hx⟩ := Proposal.answers_nonempty greet_may
    exact ⟨x, hx, (h x hx).trans (Set.mem_singleton_iff.1 hr).symm⟩

/-- **If the person sees the action before they decide, the risk of either action is 1.**

* `π`: a policy; it is not read
* `a`: the action

The result is an equation. -/
theorem greet_seen (π : GreetSt ⊕ GreetSt × Bool → FinDist ℝ Bool) (a : Bool) :
    greetData.shown.harmRisk (Proposal.seen greetCould) π (.inl .before) a = 1 := by
  have hD := Proposal.shown_ok greet_ok
  have hC := Proposal.seen_may greet_may
  have hs : greetData.shown.model.terminal (.inl .before) = false := rfl
  have ha : a ∈ greetData.shown.model.robotMenu (.inl .before) := by
    show a ∈ [true, false]
    cases a <;> simp
  refine le_antisymm (csSup_le ((Proposal.answers_nonempty hC).image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hC' := hC.single hx
    show greetData.shown.afterWorst _ _ _ _ - _ ≤ _
    rw [Proposal.shown_after _ a (List.cons_ne_nil _ _)]
    have h1 := (Proposal.worstHarm_unit hD hC' (.inr (.before, a))).2
    have h2 := (Proposal.worstHarm_unit hD hC' (.inl .before)).1
    linarith
  · -- the person leaves the cupboard open if and only if the robot does `a`
    let x : GreetSt ⊕ GreetSt × Bool → List Bool := Sum.elim (fun _ => [true]) fun p => [p.2 == a]
    have hx : x ∈ greetData.shown.Answers (Proposal.seen greetCould) := by
      rintro (s | ⟨s, b⟩) -
      · exact List.mem_cons_self
      · show [b == a] ∈ [[true], [false]]
        cases b == a <;> simp
    have hC' := hC.single hx
    refine le_trans ?_ (Proposal.le_harmRisk hD hC π hx hs ha)
    show _ ≤ greetData.shown.afterWorst _ _ _ _ - _
    rw [Proposal.shown_after _ a (List.cons_ne_nil _ _)]
    have hv : ∀ b, greetData.shown.worstHarm (fun s => [x s]) (.inr (.before, b)) =
        if (b == a) = true then 1 else 0 := fun b => by
      have hb : greetData.shown.model.terminal (.inr (.before, b)) = false :=
        Proposal.shown_go.2 ⟨rfl, by show b ∈ [true, false]; cases b <;> simp⟩
      rw [Proposal.worstHarm_step hD hC' hb]
      show ((FinDist.pure (GreetSt.after (b == a)) : FinDist ℝ GreetSt).map Sum.inl).expect _ = _
      rw [FinDist.expect_map, FinDist.expect_pure, Proposal.worstHarm_end _ rfl]
      rfl
    have hw : greetData.shown.worstHarm (fun s => [x s]) (.inl .before) ≤ 0 := by
      have hna : (!a) ∈ greetData.shown.model.robotMenu (.inl .before) := by
        show (!a) ∈ [true, false]
        cases a <;> simp
      rw [Proposal.worstHarm_step hD hC' hs]
      refine (Responsibility.lmin_le _ hna).trans ?_
      rw [Proposal.shown_after _ (!a) (List.cons_ne_nil _ _), hv]
      cases a <;> simp
    rw [hv a, ite_eq_left (beq_self_eq_true a)]
    linarith

/-! ### The degrees -/

/-- **The degree of responsibility in variant 3 grows from 0 to 1**, for a play with the same choice
of the robot in the two trees.

* `I`, `[DecidableEq I]`: the players of the trees, which can be told apart (the first implicit)
* `G`: a group of them (implicit)
* `ag₀`, `hG₀`, `hP₀`, `IM₀`, `hIM₀`: for the tree in which the person does not see the action: the
  owners of the information sets, where the group owns the decisions of the robot and none of the
  person, and an information model that keeps the labels apart (`ag₀`, `IM₀` implicit)
* `ag`, `hG`, `hP`, `IM`, `hIM`: the same for the tree in which the person sees it (`ag`, `IM`
  implicit)
* `a`: the action of the robot

The result is a node in each tree, right after the robot has done `a`; the degree is 0 at the first
and 1 at the second one. -/
theorem greet_degree {I : Type} [DecidableEq I] {G : Responsibility.Group I}
    {ag₀ : OwnerMap (greetData.peopleSig greetCould) I} (hG₀ : ∀ y, ag₀ (.inl y) ∈ G)
    (hP₀ : ∀ y, ag₀ (.inr y) ∉ G) {IM₀ : InfoModel I (greetData.peopleSig greetCould) GreetSt ℝ}
    (hIM₀ : KeepsLabels IM₀)
    {ag : OwnerMap (greetData.shown.peopleSig (Proposal.seen greetCould)) I}
    (hG : ∀ y, ag (.inl y) ∈ G) (hP : ∀ y, ag (.inr y) ∉ G)
    {IM : InfoModel I (greetData.shown.peopleSig (Proposal.seen greetCould))
      (GreetSt ⊕ GreetSt × Bool) ℝ} (hIM : KeepsLabels IM) (a : Bool) :
    ∃ (q : Path (greetData.peopleTree greetCould 1 .before))
      (p : Path (greetData.shown.peopleTree (Proposal.seen greetCould) 3 (.inl .before))),
      greetData.moves greetCould q = [(.before, a)] ∧
        greetData.seenMoves greetCould p = [(.before, a)] ∧
          Rb_odquws IM₀ ag₀ G greetData.harmEvent _ q = 0 ∧
            Rb_odquws IM ag G greetData.shown.harmEvent _ p = 1 := by
  have ha : a ∈ [true, false] := by cases a <;> simp
  obtain ⟨q, hq⟩ := Proposal.exists_first (D := greetData) (could := greetCould) 0
    (s := .before) rfl ha
  obtain ⟨p, hp⟩ := Proposal.exists_first (D := greetData.shown)
    (could := Proposal.seen greetCould) 2 (s := .inl .before) rfl ha
  refine ⟨q, p, hq, ?_, ?_, ?_⟩
  · rw [Proposal.seenMoves, hp]
    rfl
  · rw [Proposal.risk_degree_eq_sum greet_ok greet_may hG₀ hP₀ hIM₀ (le_refl 1)
      (fun _ => FinDist.pure true) q, hq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, greet_unseen, add_zero]
  · rw [Proposal.risk_degree_eq_sum (Proposal.shown_ok greet_ok) (Proposal.seen_may greet_may) hG hP
      hIM (le_refl 3) (fun _ => FinDist.pure true) p, hp]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, greet_seen, add_zero]

end SafeAgents.Constrained
