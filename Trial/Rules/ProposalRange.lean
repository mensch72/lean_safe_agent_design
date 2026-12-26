import Trial.Rules.ProposalHarm

/-!
# The ranges of the quantities of the proposed rule (trial)

For every policy of the robot, in the notation of `Trial/Rules/Proposal.lean`:

* `Proposal.canPrevent_range`: the overseer's capability to prevent a cell lies between 0 and 1;
* `Proposal.unprevented_nonneg`: so `M(s)`, what the overseer cannot prevent, is at least 0, if the
  floor `ε` lies in `(0, 1]`;
* `Proposal.reach_range`: `G(s,a)`, how well the present goal is met, lies between 0 and 1, if the
  discount factor `patience` does.

That the contributions to harm are at least 0 is `Proposal.harm_nonneg` in
`Trial/Rules/ProposalHarm.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {π : St → FinDist ℝ Ar}

/-- The next state is drawn from a probability, if the overseer plays an action of their menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `hs`: a state that is not terminal
* `x`, `hx`: an action of the overseer's menu
* `a`, `ha`: an action of the robot's menu

The result is `IsProb` for the law of the next state. -/
theorem overruled_next (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {x : Ah}
    (hx : x ∈ D.model.humanMenu D.overseer s) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    (nextLaw D.model (D.overruled x) s a).IsProb := by
  have h : (D.overruled x s).IsProb :=
    (hD.wf.joint_joint s hs).1.bind fun _ _ _ => FinDist.isProb_pure _
  exact h.bind fun q hq h0 =>
    hD.wf.form.trans_prob s hs a ha q.1 (overruled_joint hD hs hx q.1 ⟨q.2, hq, h0⟩)

/-- **The overseer's capability to prevent a cell lies between 0 and 1.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `c`: the cell
* `s`: the state

The result is both inequalities. -/
theorem canPrevent_range (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) (c : St → Bool) (s : St) :
    0 ≤ D.canPrevent c π s ∧ D.canPrevent c π s ≤ 1 := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      have e : D.canPrevent c π s = if c s then 0 else 1 := by
        refine (below_eq _ _ _).trans ?_
        simp only [hs, ite_true]
      rw [e]
      split_ifs <;> norm_num
    | false =>
      have e : D.canPrevent c π s = lmax (fun x => (π s).expect fun a =>
          (nextLaw D.model (D.overruled x) s a).expect fun s' =>
            if D.model.rank s' < D.model.rank s then D.canPrevent c π s' else 0)
          (D.model.humanMenu D.overseer s) := by
        refine (below_eq _ _ _).trans ?_
        simp only [hs, Bool.false_eq_true, ite_false]
        rfl
      obtain ⟨x, hx, e'⟩ := exists_lmax_eq (fun x => (π s).expect fun a =>
        (nextLaw D.model (D.overruled x) s a).expect fun s' =>
          if D.model.rank s' < D.model.rank s then D.canPrevent c π s' else 0)
        (hD.wf.form.humanMenu_ok s hs D.overseer).1
      have hP := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      have h : ∀ s', 0 ≤ (if D.model.rank s' < D.model.rank s then D.canPrevent c π s' else 0) ∧
          (if D.model.rank s' < D.model.rank s then D.canPrevent c π s' else 0) ≤ 1 := fun s' => by
        split_ifs with h'
        · exact ih _ h' s' rfl
        · exact ⟨le_rfl, zero_le_one⟩
      rw [e, e']
      exact ⟨le_expect_of_charged hP fun a ha => le_expect_of_charged
          (overruled_next hD hs hx ((hπ s).1 a ha)) fun s' _ => (h s').1,
        expect_le_of_charged hP fun a ha => expect_le_of_charged
          (overruled_next hD hs hx ((hπ s).1 a ha)) fun s' _ => (h s').2⟩

/-- **What the overseer cannot prevent is at least 0.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `π`, `hπ`: a policy of the robot
* `κ`: the exponent of the deficit
* `ε`, `hε`, `hε1`: its floor, with `0 < ε ≤ 1`
* `s`: the state

The result is `0 ≤ M(s)`. -/
theorem unprevented_nonneg (hD : D.Ok) (hπ : IsPolicy D.model.robotMenu π) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (s : St) : 0 ≤ D.unprevented κ ε π s := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
  have h1 : max ε (D.canPrevent c π s) ≤ 1 := max_le hε1 (canPrevent_range hD hπ c s).2
  have h2 : 1 ≤ (max ε (D.canPrevent c π s))⁻¹ :=
    (one_le_inv₀ (hε.trans_le (le_max_left _ _))).2 h1
  exact sub_nonneg.2 (one_le_pow₀ h2)

/-- **How well the present goal is met lies between 0 and 1.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h0`, `h1`: the discount factor `patience` lies between 0 and 1
* `π`, `hπ`: a policy of the robot
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the robot's menu

The result is both inequalities. -/
theorem reach_range (hD : D.Ok) (h0 : 0 ≤ D.patience) (h1 : D.patience ≤ 1)
    (hπ : IsPolicy D.model.robotMenu π) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : 0 ≤ D.reach π s a ∧ D.reach π s a ≤ 1 := by
  have hg := hD.goal_mem s hs
  have hJ := hD.wf.cond_joint _ _ hg s hs
  have hP : (nextLaw D.model (D.model.cond D.principal (D.goal s)) s a).IsProb :=
    hJ.1.bind fun q hq h => hD.wf.form.trans_prob s hs a ha q.1 (hJ.2 q.1 ⟨q.2, hq, h⟩)
  exact ⟨le_expect_of_charged hP fun s' _ => paperC_nonneg ⟨hD.wf, hπ⟩ hg h0 s',
    expect_le_of_charged hP fun s' _ => paperC_le_one ⟨hD.wf, hπ⟩ hg h0 h1 s'⟩

end Proposal

end SafeAgents.Constrained
