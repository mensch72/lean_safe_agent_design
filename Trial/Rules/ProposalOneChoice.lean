import SafeAgents.Power.Axioms.LimitI
import Trial.Rules.ProposalStrict

/-!
# Trial: A contribution to harm, given the later choices, is the degree of a single decision

The second reading of the contribution to harm in `Trial/Rules/Proposal.lean` (`Proposal.harmGiven`)
says how much more likely harm is after an action than after the best action now, given what the
robot will really do later. This file relates it to the backward degrees of the responsibility
library.

* **`Proposal.oneChoice`**: the same data, but the robot decides at one state only. At every other
  state its policy is played by chance; there its menu has one action, so nothing is decided.
* **`Proposal.given_degrees`**: in the tree of a play of these data, the degree of the robot for the
  harm is the second reading of the contribution of its one decision, in the variants 1, 2, 3 and 4
  of the library.

So each contribution of the second reading is a degree of responsibility: of one decision, in a tree
in which the later decisions of the robot count as chance. This tree differs from choice to choice.
So the sum over a play adds up degrees of different trees; it can exceed the probability of harm
(`Trial/Rules/ProposalHarmLate.lean`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `Proposal.oneChoice`.
-/

namespace SafeAgents.Constrained

open Responsibility (Path OwnerMap lmin exists_lmin_eq lmin_congr Rb_lbods Rb_quwods Rb_odquws
  Rb_odquwns)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable [DecidableEq St]

/-- **The data in which the robot decides at one state only.** At every other state chance draws the
robot's action from the policy `π`, and the menu is cut down to its first action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `[DecidableEq St]`: states can be told apart
* `D`: the data
* `π`: the robot's policy, which chance plays at the other states
* `s₀`: the state at which the robot decides

The result is data of the proposed rule with the same states. -/
noncomputable def oneChoice (D : Proposal n St Ar Ah Γ Θ) (π : St → FinDist ℝ Ar) (s₀ : St) :
    Proposal n St Ar Ah Γ Θ :=
  { D with
    model := { D.model with
      robotMenu := fun s => if s = s₀ then D.model.robotMenu s else (D.model.robotMenu s).take 1
      trans := fun s a as => if s = s₀ then D.model.trans s a as else
        (π s).bind fun b => D.model.trans s b as } }

variable {D : Proposal n St Ar Ah Γ Θ} {π : St → FinDist ℝ Ar} {s₀ : St}

/-- an action of the cut menu is an action of the menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `π`, `s₀`: the data, the policy and the state of the one decision (implicit)
* `s`, `a`, `h`: a state and an action of its cut menu

The result is that the action is on the menu of `D`. -/
theorem oneChoice_mem {s : St} {a : Ar} (h : a ∈ (D.oneChoice π s₀).model.robotMenu s) :
    a ∈ D.model.robotMenu s := by
  have h' : a ∈ if s = s₀ then D.model.robotMenu s else (D.model.robotMenu s).take 1 := h
  split_ifs at h' with e
  · exact h'
  · exact List.mem_of_mem_take h'

/-- **These data obey the laws.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `s₀`: the state of the one decision

The result is `Ok`. -/
theorem oneChoice_ok (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) (s₀ : St) :
    (D.oneChoice π s₀).Ok where
  wf := {
    form := {
      robotMenu_ok := fun s hs => by
        have h := hD.wf.form.robotMenu_ok s hs
        show (if s = s₀ then D.model.robotMenu s else (D.model.robotMenu s).take 1) ≠ [] ∧
          (if s = s₀ then D.model.robotMenu s else (D.model.robotMenu s).take 1).Nodup
        split_ifs
        · exact h
        · refine ⟨fun e => h.1 ?_, h.2.sublist (List.take_sublist _ _)⟩
          exact (List.take_eq_nil_iff.1 e).resolve_left one_ne_zero
      humanMenu_ok := hD.wf.form.humanMenu_ok
      trans_prob := fun s hs a ha as has => by
        have h := hD.wf.form.trans_prob s hs
        show (if s = s₀ then D.model.trans s a as else
          (π s).bind fun b => D.model.trans s b as).IsProb
        split_ifs
        · exact h a (oneChoice_mem ha) as has
        · exact ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).bind fun q hq h0 =>
            h q.1 ((hπ s).1 q.1 ⟨q.2, hq, h0⟩) as has
      rank_lt := fun s hs a ha as has s' h => by
        have h' : (if s = s₀ then D.model.trans s a as else
          (π s).bind fun b => D.model.trans s b as).Charges s' := h
        split_ifs at h'
        · exact hD.wf.form.rank_lt s hs a (oneChoice_mem ha) as has s' h'
        · obtain ⟨b, hb, h''⟩ := FinDist.Charges.of_bind h'
          exact hD.wf.form.rank_lt s hs b ((hπ s).1 b hb) as has s' h'' }
    goals_nodup := hD.wf.goals_nodup
    cond_joint := hD.wf.cond_joint
    joint_joint := hD.wf.joint_joint
    coverage := hD.wf.coverage }
  nodup := hD.nodup
  ne_nil := hD.ne_nil
  belief_prob := hD.belief_prob
  given_joint := hD.given_joint
  mixture := hD.mixture
  goal_mem := hD.goal_mem

/-- the expected value at the next state: at the state of the decision it is that of `D`, elsewhere
the mean over the policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `π`, `s₀`: the data, the policy and the state of the one decision (implicit)
* `f`: a function of the state
* `a`: an action

The result is both facts. -/
theorem oneChoice_after (f : St → ℝ) (a : Ar) :
    (D.oneChoice π s₀).after f s₀ a = D.after f s₀ a ∧ ∀ s, s ≠ s₀ →
      (D.oneChoice π s₀).after f s a = (π s).expect (D.after f s) := by
  constructor
  · show ((D.model.joint s₀).bind fun as => if s₀ = s₀ then D.model.trans s₀ a as else
      (π s₀).bind fun b => D.model.trans s₀ b as).expect f = _
    simp only [ite_true]
    rfl
  · intro s hs
    show ((D.model.joint s).bind fun as => if s = s₀ then D.model.trans s a as else
      (π s).bind fun b => D.model.trans s b as).expect f = _
    simp only [hs, ite_false]
    rw [FinDist.expect_bind]
    refine (congrArg _ (funext fun as => FinDist.expect_bind _ _ _)).trans
      ((limitI_expect_comm _ _ _).trans (congrArg _ (funext fun b => ?_)))
    show _ = ((D.model.joint s).bind fun as => D.model.trans s b as).expect f
    rw [FinDist.expect_bind]

/-- away from the one decision, the least probability of harm is the value after any action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`, `π`, `hπ`, `s₀`: as in `oneChoice_ok`
* `s`, `hs`, `hs₀`: another state, which is not terminal
* `a`: an action

The result is the equation. -/
theorem oneChoice_least (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) {s : St}
    (hs : D.model.terminal s = false) (hs₀ : s ≠ s₀) (a : Ar) :
    (D.oneChoice π s₀).leastHarm s =
      (D.oneChoice π s₀).after (D.oneChoice π s₀).leastHarm s a := by
  have hD' := oneChoice_ok hD hπ s₀
  obtain ⟨b, -, e⟩ := exists_lmin_eq ((D.oneChoice π s₀).after (D.oneChoice π s₀).leastHarm s)
    (hD'.wf.form.robotMenu_ok s hs).1
  rw [leastHarm_step hD' hs, e, (oneChoice_after _ _).2 s hs₀, (oneChoice_after _ _).2 s hs₀]

/-- **After the one decision, the least probability of harm is the probability of harm** in the
original data, if the robot follows its policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`, `π`, `hπ`, `s₀`: as in `oneChoice_ok`
* `s`, `h`: a state of lower rank than the state of the decision

The result is the equation. -/
theorem oneChoice_later (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) {s : St}
    (h : D.model.rank s < D.model.rank s₀) :
    (D.oneChoice π s₀).leastHarm s = D.harmChance π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [(harm_end π hs).2]
      exact (harm_end (D := D.oneChoice π s₀) π hs).1
    | false =>
      have hs₀ : s ≠ s₀ := by
        rintro rfl
        exact lt_irrefl _ h
      obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
      rw [oneChoice_least hD hπ hs hs₀ a, (oneChoice_after _ _).2 s hs₀, harmChance_step hD hπ hs]
      exact FinDist.expect_congr _ _ _ fun b hb h0 => after_reads hD hs
        ((hπ s).1 b.1 ⟨b.2, hb, h0⟩) fun s' hs' => ih _ hs' (hs'.trans h) rfl

/-- **The contributions of the first reading in these data**: at the one decision it is the second
reading of the original data; elsewhere it is 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`, `π`, `hπ`, `s₀`: as in `oneChoice_ok`
* `π'`: a policy; it is not read
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its cut menu

The result is the equation. -/
theorem oneChoice_harm (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) (π' : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ (D.oneChoice π s₀).model.robotMenu s) :
    (D.oneChoice π s₀).harmLeast π' s a = if s = s₀ then D.harmGiven π s₀ a else 0 := by
  split_ifs with e
  · subst e
    have hD' := oneChoice_ok hD hπ s
    have h : ∀ b ∈ D.model.robotMenu s, (D.oneChoice π s).after (D.oneChoice π s).leastHarm s b =
        D.after (D.harmChance π) s b := fun b hb =>
      (oneChoice_after _ _).1.trans (after_reads hD hs hb fun s' hs' => oneChoice_later hD hπ hs')
    have hm : (D.oneChoice π s).model.robotMenu s = D.model.robotMenu s :=
      ite_eq_left (rfl : s = s)
    rw [harmLeast, leastHarm_step hD' hs, hm, h a (oneChoice_mem ha), lmin_congr _ h]
    rfl
  · rw [harmLeast, ← oneChoice_least hD hπ hs e a, sub_self]

variable [Fintype St] {I : Type} [DecidableEq I]

/-- **The second reading is the degree of one decision.** In the tree of a play in which the robot
decides at `s₀` only and its later choices are drawn by chance, the backward degree of
responsibility of the robot for the harm is the contribution of this decision in the second reading,
in the variants 1, 2, 3 and 4 of the library.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`: the data and their laws
* `π`, `hπ`: the robot's policy
* `s₀`: the state of the one decision, at which the play starts
* `ag`, `G`, `hG`: the owners of the information sets, and a group that owns all of them; for
  example the robot alone
* `IM`, `hIM`: an information model that keeps the states apart, for the variants 2 to 4
* `N`, `hN`: a bound of the number of choices that is at least the rank of the start state
* `p`: the way from the start to a node

The result is the list of the four equations. The sum on the right counts `ρ(s₀, a)` for the
decision at `s₀`, if the way goes through it, and 0 for each later state. -/
theorem given_degrees (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) (s₀ : St)
    {ag : OwnerMap (D.oneChoice π s₀).playSig I} {G : Responsibility.Group I} (hG : ∀ y, ag y ∈ G)
    {IM : Responsibility.InfoModel I (D.oneChoice π s₀).playSig St ℝ} (hIM : KeepsLabels IM)
    {N : ℕ} (hN : D.model.rank s₀ ≤ N) (p : Path ((D.oneChoice π s₀).robotTree N s₀)) :
    let x := (((D.oneChoice π s₀).choices p).map fun c =>
      if c.1 = s₀ then D.harmGiven π s₀ c.2 else 0).sum
    Rb_lbods ag G (D.oneChoice π s₀).harmEvent ((D.oneChoice π s₀).robotTree N s₀) p = x ∧
      Rb_quwods IM ag G (D.oneChoice π s₀).harmEvent ((D.oneChoice π s₀).robotTree N s₀) p = x ∧
      Rb_odquws IM ag G (D.oneChoice π s₀).harmEvent ((D.oneChoice π s₀).robotTree N s₀) p = x ∧
      Rb_odquwns IM ag G (D.oneChoice π s₀).harmEvent ((D.oneChoice π s₀).robotTree N s₀) p =
        x := by
  intro x
  have hD' := oneChoice_ok hD hπ s₀
  have h : (((D.oneChoice π s₀).choices p).map fun c =>
      (D.oneChoice π s₀).harmLeast π c.1 c.2).sum = x :=
    congrArg List.sum (List.map_congr_left fun c hc =>
      oneChoice_harm hD hπ π (choices_ok hD' hN p hc).1 (choices_ok hD' hN p hc).2)
  exact h ▸ degrees_eq_sum hD' hG hIM hN π p

end Proposal

end SafeAgents.Constrained
