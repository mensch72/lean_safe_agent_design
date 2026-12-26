import SafeAgents.Rules.ProposalKnownDegree

/-!
# People see the action before they decide

In the tree of a play in which people decide (`Proposal.peopleTree`), they do so without having seen
the robot's action of the same round. This file has the other version. Each round is split into two:
in the first the robot takes an action, and nothing else happens; in the second the robot waits, and
the people decide after they have seen the action. The split model is again a model with rounds
(`Proposal.shown`), so everything that is proved about trees holds for it too.

Two values are compared here, state by state:

* **`shown_worst`**: the least chance of harm that the robot can guarantee, whatever people do, is
  the same whether they see the action or not. For an action that everybody has seen it is the worst
  mean after this action.
* **`shown_helped`**: the least chance of harm that the robot and the people can reach together is
  the same, too.

What a single action contributes to the harm, and the sums over a play as degrees of responsibility,
are in `Trial/Rules/VersionsSeenDegree.lean`; the same on hierarchies of models is in
`Trial/Rules/VersionsSeenHier.lean`. There the third reading, the risk, can grow, in the example of
`Trial/Rules/VersionsSeenExample.lean` from 0 to 1.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax lmin_congr lmax_congr lmax_le le_lmax lmin_le le_lmin)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

/-! ### The split model -/

section Defs

open Classical

/-- **The model in which each round is split into two.** The new states are the pairs of a state and
an action that the robot has taken there and that everybody has seen.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's actions, the humans'
  actions, the goals of the humans (implicit)
* `M`: the model

The result is a model on the states and the pairs. From a state the robot's action `a` leads to the
pair `(s, a)`, whatever the humans do. At a pair the robot can only repeat `a`, the humans have
their actions of the state, and the next state is drawn as in `M`. Pairs that cannot occur are end
states. -/
noncomputable def shownModel (M : RoundModel n St Ar Ah Γ ℝ) :
    RoundModel n (St ⊕ St × Ar) Ar Ah Γ ℝ where
  terminal := Sum.elim M.terminal fun p => !decide (M.terminal p.1 = false ∧ p.2 ∈ M.robotMenu p.1)
  robotMenu := Sum.elim M.robotMenu fun p => [p.2]
  humanMenu h := Sum.elim (M.humanMenu h) fun p => M.humanMenu h p.1
  trans := Sum.elim (fun s a _ => FinDist.pure (.inr (s, a)))
    fun p _ as => (M.trans p.1 p.2 as).map .inl
  rank := Sum.elim (fun s => 2 * M.rank s + 1) fun p => 2 * M.rank p.1
  goals := M.goals
  target g := Sum.elim (M.target g) fun p => M.target g p.1
  cond h g := Sum.elim (M.cond h g) fun p => M.cond h g p.1
  joint := Sum.elim M.joint fun p => M.joint p.1
  weight := M.weight.map .inl

/-- **The data in which people see the robot's action before they decide.** Harm is at the same end
states. The other data are carried along so that the laws hold; this file reads none of them.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data

The result is data on the states and the pairs of a state and an action. -/
noncomputable def shown (D : Proposal n St Ar Ah Γ Θ) : Proposal n (St ⊕ St × Ar) Ar Ah Γ Θ where
  model := shownModel D.model
  who := D.who
  belief := Sum.elim D.belief fun p => D.belief p.1
  given θ := Sum.elim (D.given θ) fun p => D.given θ p.1
  gain θ := Sum.elim (D.gain θ) fun _ => 0
  discount := D.discount
  principal := D.principal
  goal := Sum.elim D.goal fun p => D.goal p.1
  enough := Sum.elim D.enough fun p => D.enough p.1
  patience := D.patience
  overseer := D.overseer
  cells := D.cells.map fun c => Sum.elim c fun _ => false
  harmful := Sum.elim D.harmful fun _ => false

end Defs

/-- **What the humans may do in the split model**: after they have seen the action, the same as
before; while the robot chooses, one thing only, which changes nothing.

* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions (implicit)
* `could`: what the humans may do at each state

The result is a list of joint actions for each state and each pair. -/
def seen (could : St → List (List Ah)) : St ⊕ St × Ar → List (List Ah) :=
  Sum.elim (fun s => (could s).take 1) fun p => could p.1

variable {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}

/-- A pair is no end state exactly if it can occur.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `s`, `a`: the state and the action (implicit)

The result is an equivalence. -/
theorem shown_go {s : St} {a : Ar} : D.shown.model.terminal (.inr (s, a)) = false ↔
    D.model.terminal s = false ∧ a ∈ D.model.robotMenu s := by
  classical
  show (!decide (D.model.terminal s = false ∧ a ∈ D.model.robotMenu s)) = false ↔ _
  rw [Bool.not_eq_false', decide_eq_true_iff]

/-- **The split model obeys the laws of a model with rounds.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (the first implicit)

The result is `Ok` for the split data. -/
theorem shown_ok (hD : D.Ok) : D.shown.Ok := by
  have hj : ∀ ν : St → FinDist ℝ (List Ah), D.model.IsJoint ν →
      D.shown.model.IsJoint (Sum.elim ν fun p : St × Ar => ν p.1) := by
    rintro ν h (s | ⟨s, a⟩) hs
    · exact h s hs
    · exact h s (shown_go.1 hs).1
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, hD.wf.goals_nodup, fun h g hg => hj _ (hD.wf.cond_joint h g hg),
    hj _ hD.wf.joint_joint, ?_⟩, hD.nodup, hD.ne_nil, ?_, fun θ => hj _ (hD.given_joint θ), ?_, ?_⟩
  · rintro (s | ⟨s, a⟩) hs
    · exact hD.wf.form.robotMenu_ok s hs
    · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
  · rintro (s | ⟨s, a⟩) hs h
    · exact hD.wf.form.humanMenu_ok s hs h
    · exact hD.wf.form.humanMenu_ok s (shown_go.1 hs).1 h
  · rintro (s | ⟨s, a⟩) hs b hb as has
    · exact FinDist.isProb_pure _
    · have h := shown_go.1 hs
      exact (hD.wf.form.trans_prob s h.1 a h.2 as has).map _
  · rintro (s | ⟨s, a⟩) hs b hb as has s' hs'
    · have h : s' = .inr (s, b) := by
        obtain ⟨w, hw, -⟩ := hs'
        exact (Prod.mk.inj (List.mem_singleton.1 hw)).1
      subst h
      show 2 * D.model.rank s < 2 * D.model.rank s + 1
      omega
    · have h := shown_go.1 hs
      obtain ⟨w, hw, h0⟩ := hs'
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have h1 := hD.wf.form.rank_lt s h.1 a h.2 as has y.1 ⟨y.2, hy, h0⟩
      show 2 * D.model.rank y.1 + 1 < 2 * D.model.rank s
      omega
  · rintro h (s | ⟨s, a⟩)
    · exact hD.wf.coverage h s
    · exact hD.wf.coverage h s
  · rintro (s | ⟨s, a⟩) hs
    · exact hD.belief_prob s hs
    · exact hD.belief_prob s (shown_go.1 hs).1
  · rintro (s | ⟨s, a⟩) hs
    · exact hD.mixture s hs
    · exact hD.mixture s (shown_go.1 hs).1
  · rintro (s | ⟨s, a⟩) hs
    · exact hD.goal_mem s hs
    · exact hD.goal_mem s (shown_go.1 hs).1

/-- What the humans may do in the split model are joint actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `could`, `hC`: what the humans may do, and that it is something (the first implicit)

The result is `May` for the split data. -/
theorem seen_may (hC : D.May could) : D.shown.May (seen could) where
  ne_nil := by
    rintro (s | ⟨s, a⟩) hs
    · show (could s).take 1 ≠ []
      simpa using hC.ne_nil s hs
    · exact hC.ne_nil s (shown_go.1 hs).1
  joint := by
    rintro (s | ⟨s, a⟩) hs as has
    · exact hC.joint s hs as (List.mem_of_mem_take has)
    · exact hC.joint s (shown_go.1 hs).1 as has

/-! ### The two values -/

/-- In the first half of a round the worst mean after an action is the value at the pair.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `u`, `s`, `h`: what the humans may do in the split model, and a state where this is something (the
  first two implicit)
* `f`, `a`: a function of the states and the pairs, and an action

The result is an equation. -/
theorem shown_after {u : St ⊕ St × Ar → List (List Ah)} (f : St ⊕ St × Ar → ℝ) {s : St} (a : Ar)
    (h : u (.inl s) ≠ []) : D.shown.afterWorst u f (.inl s) a = f (.inr (s, a)) := by
  obtain ⟨as, has⟩ := List.exists_mem_of_ne_nil _ h
  have e : (FinDist.pure (Sum.inr (s, a)) : FinDist ℝ (St ⊕ St × Ar)).expect f = f (.inr (s, a)) :=
    FinDist.expect_pure _ _
  exact le_antisymm (lmax_le _ h fun _ _ => e.le) (le_lmax _ has e)

/-- In the first half of a round the least mean after an action is the value at the pair.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `u`, `s`, `h`: what the humans may do in the split model, and a state where this is something (the
  first two implicit)
* `f`, `a`: a function of the states and the pairs, and an action

The result is an equation. -/
theorem shown_afterHelp {u : St ⊕ St × Ar → List (List Ah)} (f : St ⊕ St × Ar → ℝ) {s : St} (a : Ar)
    (h : u (.inl s) ≠ []) : D.shown.afterHelp u f (.inl s) a = f (.inr (s, a)) := by
  obtain ⟨as, has⟩ := List.exists_mem_of_ne_nil _ h
  have e : (FinDist.pure (Sum.inr (s, a)) : FinDist ℝ (St ⊕ St × Ar)).expect f = f (.inr (s, a)) :=
    FinDist.expect_pure _ _
  exact le_antisymm ((lmin_le _ has).trans e.le) (le_lmin _ h fun _ _ => e.ge)

section Values

variable (hD : D.Ok) (hC : D.May could) {u : St ⊕ St × Ar → List (List Ah)} (hu : D.shown.May u)
  (he : ∀ s a, D.model.terminal s = false → u (.inr (s, a)) = could s)

include hD hC hu he

/-- **The chance of harm that the robot can guarantee is the same if people see the action.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (the first implicit)
* `could`, `hC`: what the humans may do (the first implicit)
* `u`, `hu`, `he`: what they may do in the split model; after the action it is the same (the first
  implicit)
* `s`: a state

The result: the value at `s` is the same in the split model; and at a pair of a state before the end
and an action of its menu it is the worst mean after the action. -/
theorem shown_worst (s : St) : D.shown.worstHarm u (.inl s) = D.worstHarm could s ∧
    (D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      D.shown.worstHarm u (.inr (s, a)) = D.afterWorst could (D.worstHarm could) s a) := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    have mid : D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
        D.shown.worstHarm u (.inr (s, a)) = D.afterWorst could (D.worstHarm could) s a := by
      intro hs a ha
      rw [worstHarm_step (shown_ok hD) hu (shown_go.2 ⟨hs, ha⟩)]
      show lmax (fun as => ((D.model.trans s a as).map Sum.inl).expect _) (u (.inr (s, a))) = _
      rw [he s a hs]
      refine lmax_congr _ fun as has => ?_
      rw [FinDist.expect_map]
      refine FinDist.expect_congr _ _ _ fun y hy h0 => ?_
      exact (ih _ (hD.wf.form.rank_lt s hs a ha as (hC.joint s hs as has) _ ⟨y.2, hy, h0⟩)
        y.1 rfl).1
    refine ⟨?_, mid⟩
    cases hs : D.model.terminal s with
    | true => rw [worstHarm_end u (show D.shown.model.terminal (.inl s) = true from hs),
        worstHarm_end could hs]; rfl
    | false =>
      rw [worstHarm_step (shown_ok hD) hu (show D.shown.model.terminal (.inl s) = false from hs),
        worstHarm_step hD hC hs]
      refine lmin_congr _ fun a ha => ?_
      rw [← mid hs a ha]
      exact shown_after _ a (hu.ne_nil _ hs)

/-- **The least chance of harm with help is the same if people see the action.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (the first implicit)
* `could`, `hC`: what the humans may do (the first implicit)
* `u`, `hu`, `he`: what they may do in the split model; after the action it is the same (the first
  implicit)
* `s`: a state

The result: the value at `s` is the same in the split model; and at a pair of a state before the end
and an action of its menu it is the least mean after the action. -/
theorem shown_helped (s : St) : D.shown.helpedHarm u (.inl s) = D.helpedHarm could s ∧
    (D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      D.shown.helpedHarm u (.inr (s, a)) = D.afterHelp could (D.helpedHarm could) s a) := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    have mid : D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
        D.shown.helpedHarm u (.inr (s, a)) = D.afterHelp could (D.helpedHarm could) s a := by
      intro hs a ha
      rw [helpedHarm_step (shown_ok hD) hu (shown_go.2 ⟨hs, ha⟩)]
      show lmin (fun as => ((D.model.trans s a as).map Sum.inl).expect _) (u (.inr (s, a))) = _
      rw [he s a hs]
      refine lmin_congr _ fun as has => ?_
      rw [FinDist.expect_map]
      refine FinDist.expect_congr _ _ _ fun y hy h0 => ?_
      exact (ih _ (hD.wf.form.rank_lt s hs a ha as (hC.joint s hs as has) _ ⟨y.2, hy, h0⟩)
        y.1 rfl).1
    refine ⟨?_, mid⟩
    cases hs : D.model.terminal s with
    | true => rw [helpedHarm_end u (show D.shown.model.terminal (.inl s) = true from hs),
        helpedHarm_end could hs]; rfl
    | false =>
      rw [helpedHarm_step (shown_ok hD) hu (show D.shown.model.terminal (.inl s) = false from hs),
        helpedHarm_step hD hC hs]
      refine lmin_congr _ fun a ha => ?_
      rw [← mid hs a ha]
      exact shown_afterHelp _ a (hu.ne_nil _ hs)

end Values

end Proposal

end SafeAgents.Constrained
