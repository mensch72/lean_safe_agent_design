import SafeAgents.Rules.HierProposal
import SafeAgents.Rules.ProposalExists
import Trial.Rules.VersionsHabit

/-!
# From the robot's habits to the policy that fits its own consequences

People's power is computed under the robot's policy, and the rule computes a policy from people's
power. Another version of the rules of this project computes people's power under some *given*
behaviour of the robot, for example its present habits, and applies the rule once. This file shows
how the two versions belong together: where every play ends, the rule applied again and again leads
from any habits to the one policy that fits its own consequences, and stays there. A situation is
settled as soon as the number of steps is greater than its rank.

* **`Proposal.habits_end`**: the proposed rule in rounds, if both references read later choices
  only. `Proposal.habits_end_finite`: with finitely many states one number of steps is enough.
* **`HierProposal.habits_end`**: the proposed rule on a hierarchy of models.
* **`OpenHier.habits_end`**: the note's rule on a hierarchy of models. `OpenHier.noted` is one
  application of it: `Hierarchy.metricPi` for the hierarchy under the habits.

If a reference is the robot's own present value, the habits can decide where the robot ends; see
`Trial/Rules/VersionsHabitHome.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained

/-! ### In rounds -/

namespace Constrained

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- **The proposed rule in rounds, read as a rule that is computed state by state.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `v`: the versions of the quantities

The result is the rule with the ranks, the menus and the scores of the proposed rule. -/
noncomputable def Proposal.stepRule (D : Proposal n St Ar Ah Γ Θ) (b : Strengths)
    (v : Versions St Ar) : StepRule St Ar where
  rank := D.model.rank
  moves s := D.model.terminal s = false
  menu := D.model.robotMenu
  score p := D.score b v (D.policy p)

/-- A behaviour obeys the proposed rule if and only if it follows the rule of `Proposal.stepRule`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `v`: the versions of the quantities
* `p`: the behaviour

The result is an equivalence, by definition. -/
theorem Proposal.obeys_iff_follows (D : Proposal n St Ar Ah Γ Θ) (b : Strengths)
    (v : Versions St Ar) (p : St → Ar → ℝ) : D.Obeys b v p ↔ (D.stepRule b v).Follows p := Iff.rfl

/-- The scores of the proposed rule read later choices only, if both references do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`, `hD`: the data and their laws
* `b`: how strongly each part counts
* `v`, `hv`: the versions, and what their measures read
* `hr`, `hm`: the reference and the level read later choices only
* `p`, `p'`, `hp`, `hp'`: two behaviours that give laws on the menus
* `s`, `hs`: a state that is not terminal
* `h`: the behaviours agree at every later state
* `a`, `ha`: an action of the menu

The result is that both scores agree. -/
theorem Proposal.stepRule_reads {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) (b : Strengths)
    {v : Versions St Ar} (hv : v.Fits D) (hr : D.Later v.ref) (hm : D.Later v.cap)
    (p p' : St → Ar → ℝ) (hp : (D.stepRule b v).Laws p) (hp' : (D.stepRule b v).Laws p') (s : St)
    (hs : (D.stepRule b v).moves s) (h : (D.stepRule b v).SameLater p p' s) (a : Ar)
    (ha : a ∈ (D.stepRule b v).menu s) :
    (D.stepRule b v).score p s a = (D.stepRule b v).score p' s a := by
  refine Proposal.score_reads hD b hv hr hm hs ha (Proposal.policy_isPolicy hD hp)
    (Proposal.policy_isPolicy hD hp') fun s' h' => ?_
  unfold Proposal.policy
  cases ht : D.model.terminal s' with
  | true => rfl
  | false => rw [h s' ht h']

/-- **In rounds, the proposed rule applied again and again leads from any habits to the one
behaviour that follows it**, if the reference and the level read later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`, `hD`: the data and their laws
* `b`: how strongly each part counts; any real numbers
* `v`, `hv`: the versions, and what their measures read
* `hr`, `hm`: the reference and the level read later choices only

The result is a behaviour `q` that follows the rule. For all habits `p` that give laws on the menus,
the behaviour after `k` steps is `q` at every state that is not terminal and has a rank below
`k`. -/
theorem Proposal.habits_end {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) (b : Strengths)
    {v : Versions St Ar} (hv : v.Fits D) (hr : D.Later v.ref) (hm : D.Later v.cap) :
    ∃ q, D.Obeys b v q ∧
      ∀ p : St → Ar → ℝ, (∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s)) →
        ∀ s, D.model.terminal s = false → ∀ k, D.model.rank s < k →
          (D.stepRule b v).applied^[k] p s = q s :=
  StepRule.habits_end (R := D.stepRule b v) (fun s hs => (hD.wf.form.robotMenu_ok s hs).1)
    (fun s hs => (hD.wf.form.robotMenu_ok s hs).2) (Proposal.stepRule_reads hD b hv hr hm)

/-- **With finitely many states one number of steps is enough**, for all states and from all habits.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `[Finite St]`: finitely many states
* `D`, `hD`: the data and their laws
* `b`: how strongly each part counts; any real numbers
* `v`, `hv`: the versions, and what their measures read
* `hr`, `hm`: the reference and the level read later choices only

The result is a behaviour `q` that follows the rule and a number `K`. From all habits that give laws
on the menus, the behaviour after `K` or more steps is `q` at every state that is not terminal. -/
theorem Proposal.habits_end_finite [Finite St] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    (b : Strengths) {v : Versions St Ar} (hv : v.Fits D) (hr : D.Later v.ref)
    (hm : D.Later v.cap) :
    ∃ q, D.Obeys b v q ∧ ∃ K : ℕ,
      ∀ p : St → Ar → ℝ, (∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s)) →
        ∀ k, K ≤ k → ∀ s, D.model.terminal s = false → (D.stepRule b v).applied^[k] p s = q s :=
  StepRule.habits_end_finite (R := D.stepRule b v)
    (fun s hs => (hD.wf.form.robotMenu_ok s hs).1)
    (fun s hs => (hD.wf.form.robotMenu_ok s hs).2) (Proposal.stepRule_reads hD b hv hr hm)

end Constrained

/-! ### On a hierarchy of models -/

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

/-- **On a hierarchy, a rule with limits applied again and again leads from any habits to the one
policy that follows it**, if the reference and the cap read later choices only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `rest`, `hrest`: the rest of the score, which reads later choices only
* `b`, `b'`: the weights of the penalties
* `r`, `m`, `hr`, `hm`: the reference and the cap, which read later choices only
* `after`, `hafter`: the second level after an action, which reads later choices only

The result is a policy `q` that follows the rule. For all habits `p` that give laws on the menus,
the policy after `k` steps is `q` in every situation of rank below `k` where the robot chooses. -/
theorem OpenHier.limited_habits_end [Fintype H] {N : OpenHier H A Ar ι St} (hN : N.Ok)
    {rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hrest : N.LaterOnly rest) (b : ℝ → ℝ)
    (b' : ℝ) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : N.LaterOnly fun p s _ => r p s)
    (hm : N.LaterOnly fun p s _ => m p s)
    {after : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hafter : N.LaterOnly after) :
    ∃ q, (N.rule (N.limitScore rest b b' r m after)).Follows q ∧
      ∀ p, N.Laws p → ∀ s, N.Moves s → ∀ k, N.base.rank s < k →
        (N.rule (N.limitScore rest b b' r m after)).applied^[k] p s = q s := by
  refine StepRule.habits_end (R := N.rule (N.limitScore rest b b' r m after))
    (fun s hs => Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty)
    (fun s _ => Finset.nodup_toList _) fun p p' hp hp' s hs hl a ha => ?_
  have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
  show N.limitScore rest b b' r m after p s a = N.limitScore rest b b' r m after p' s a
  have h1 : r p s = r p' s := hr p p' hp hp' s hs hl a ha'
  have h2 : m p s = m p' s := hm p p' hp hp' s hs hl a ha'
  unfold OpenHier.limitScore
  rw [hrest p p' hp hp' s hs hl a ha', hafter p p' hp hp' s hs hl a ha',
    OpenHier.Q_congr hN hs hl ha', h1, h2]

/-- **On a hierarchy, the proposed rule applied again and again leads from any habits to the one
policy that obeys it**, if the reference and the cap read later choices only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans; the situations may be infinitely many
* `hD`: the laws of the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `harm`, `hh`: the contribution to harm, which reads later choices only, as both readings do
  (`HierProposal.harm_later`)
* `r`, `m`, `hr`, `hm`: the reference and the cap, which read later choices only

The result is a policy `q` that obeys the rule. For all habits `p` that give laws on the menus, the
policy after `k` steps is `q` in every situation of rank below `k` where the robot chooses. -/
theorem HierProposal.habits_end [Fintype H] {D : HierProposal H A Ar B Γ Θ ι St} (hD : D.Ok)
    (b : Strengths) (κ : ℕ) (ε : ℝ) {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    (hh : D.hier.LaterOnly harm) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (hr : D.hier.LaterOnly fun p s _ => r p s) (hm : D.hier.LaterOnly fun p s _ => m p s) :
    ∃ q, D.Obeys b κ ε harm r m q ∧ ∀ p, D.hier.Laws p → ∀ s, D.hier.Moves s →
      ∀ k, D.hier.base.rank s < k → (D.theRule b κ ε harm r m).applied^[k] p s = q s :=
  OpenHier.limited_habits_end hD.hier (rest_later hD b hh) b.power b.steer hr hm
    (unpreventedAfter_later hD κ ε)

/-! ### The note's rule -/

namespace OpenHier

variable {N : OpenHier H A Ar ι St}

open Classical in
/-- **The note's rule applied once to given habits.** The capabilities of the humans, long-term
power and the values of the actions are computed in the hierarchy under the habits, and the rule
gives a new policy for them. Where the robot does not choose, nothing changes.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `p`: the habits: a weight for every situation and action
* `s`: the situation
* `a`: the action

The result is the new weight of the action. -/
noncomputable def noted [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  if N.Moves s then (N.under p).metricPi N.par (fun h s => N.edgeV h (flat s))
    (fun s => N.edgeVL (flat s)) (lift s) a else p s a

/-- A policy is consistent if and only if one application of the note's rule gives it back.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data (implicit)
* `p`: the policy

The result is an equivalence. -/
theorem noted_iff [Fintype H] (p : Sit ι St → Ar → ℝ) : N.noted p = p ↔ N.Consistent p := by
  constructor
  · intro h s hs a
    refine (congrFun (congrFun h s) a).symm.trans ?_
    exact ite_eq_left hs
  · intro h
    funext s a
    by_cases hs : N.Moves s
    · exact (ite_eq_left hs).trans (h s hs a).symm
    · exact ite_eq_right hs

/-- One application of the note's rule is one application of the rule that is computed state by
state.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data (implicit)
* `p`: the habits

The result is an equation. -/
theorem noted_eq [Fintype H] (p : Sit ι St → Ar → ℝ) : N.noted p = N.noteRule.applied p := by
  funext s a
  by_cases hs : N.Moves s
  · rw [StepRule.applied_move p (R := N.noteRule) hs]
    refine (ite_eq_left hs).trans ?_
    have e : (N.under p).menuAt (lift s) = N.base.menuAt s := by cases s <;> rfl
    have e2 : ∀ c, (2 : ℝ) ^ (N.par.β * N.Q p s c) = Real.exp (N.noteRule.score p s c) :=
      fun c => Real.rpow_def_of_pos two_pos _
    show _ = (boltz (N.base.menuAt s).toList (N.noteRule.score p s)).toFinsupp a
    unfold metricPi softRule
    rw [e]
    by_cases ha : a ∈ N.base.menuAt s
    · rw [ite_eq_left ha, boltz_apply (Finset.nodup_toList _) _ (Finset.mem_toList.2 ha),
        Finset.sum_map_toList]
      exact congrArg₂ (· / ·) (e2 a) (Finset.sum_congr rfl fun c _ => e2 c)
    · rw [ite_eq_right ha, boltz_apply_out _ fun h' => ha (Finset.mem_toList.1 h')]
  · rw [StepRule.applied_rest p (R := N.noteRule) hs]
    exact ite_eq_right hs

/-- **The note's rule applied again and again leads from any habits to the one policy that is
consistent with it.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans; the states, the models and the chains of models may be
  infinitely many
* `N`: the data (implicit)
* `hN`: the laws of the data

The result is a policy `q` that is consistent. For all habits `p` that give laws on the menus, the
policy after `k` steps is `q` in every situation of rank below `k` where the robot chooses. -/
theorem habits_end [Fintype H] (hN : N.Ok) :
    ∃ q, N.Consistent q ∧ ∀ p, N.Laws p → ∀ s, N.Moves s → ∀ k, N.base.rank s < k →
      N.noted^[k] p s = q s := by
  obtain ⟨q, hq, h⟩ := StepRule.habits_end (R := N.noteRule)
    (fun s hs => Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty)
    (fun s _ => Finset.nodup_toList _)
    fun p p' _ _ s hs hl a ha => congrArg (fun q => Real.log 2 * (N.par.β * q))
      (Q_congr hN hs hl (Finset.mem_toList.1 ha))
  refine ⟨q, (consistent_iff hN q).2 hq, fun p hp s hs k hk => ?_⟩
  rw [show N.noted = N.noteRule.applied from funext noted_eq]
  exact h p hp s hs k hk

end OpenHier

end SafeAgents
