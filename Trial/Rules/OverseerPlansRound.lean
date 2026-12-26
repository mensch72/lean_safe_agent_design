import SafeAgents.CIRL.BeliefAlg
import SafeAgents.Rules.ProposalWorst
import Trial.Rules.ProposalRange

/-!
# The overseer's capability is the best of all its plans, in rounds

`Proposal.canPrevent c π s` is computed backwards. Here it is shown to be the greatest chance, over
all strategies of the overseer, that a play from `s` does not end in the cell `c`, while the robot
follows `π` and the other humans behave as the model says (`Proposal.canPrevent_isGreatest`). A
strategy may be random and may read the whole past, but not the robot's present action, since all
move at the same time. A plan that names one action for each state is enough
(`Proposal.exists_plan`).

In rounds no further law is needed: a state reached under an order of the overseer is a state that
follows a joint action on the menus, so it is a later one. On hierarchies of models the moves under
an order are data of their own, and there it is a law to be asked for
(`Trial/Rules/OverseerPlans.lean`).
-/

namespace SafeAgents.Constrained

open Responsibility (lmax lmax_le le_lmax exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **How the humans behave if the overseer follows a strategy** and the others do what the model
says.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `σ`: the strategy: for the past, a list of the earlier states with the robot's actions there, and
  the present state a law on the overseer's actions

The result is a behaviour of the humans; it does not read the robot's present action. -/
noncomputable def steeredBy (σ : List (St × Ar) → St → FinDist ℝ Ah) : People St Ar Ah :=
  fun past s _ => (σ past s).bind fun x => D.overruled x s

/-- **The strategy uses the overseer's actions only**, and gives probabilities, at every state
before the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `σ`: the strategy

The result is a proposition. -/
def CanFollow (σ : List (St × Ar) → St → FinDist ℝ Ah) : Prop :=
  ∀ past s, D.model.terminal s = false →
    (σ past s).IsProb ∧ ∀ x, (σ past s).Charges x → x ∈ D.model.humanMenu D.overseer s

/-- **The chance that the play does not end in the cell**, if the humans behave in a given way.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `c`: the cell, a set of end states
* `ν`: the way in which the humans behave
* `π`: the robot's policy
* `k`: how many steps are still looked at; the play has ended after as many as the rank says
* `past`: the past
* `s`: the present state

The result is a number: the chance of harm (`harmIf`), if all end states outside the cell counted as
harm. -/
noncomputable def prevents (c : St → Bool) (ν : People St Ar Ah) (π : St → FinDist ℝ Ar) (k : ℕ)
    (past : List (St × Ar)) (s : St) : ℝ :=
  ({ D with harmful := fun s => !c s } : Proposal n St Ar Ah Γ Θ).harmIf ν π k past s

variable {D}

/-! ### One step -/

/-- At an end state the chance is 1 outside the cell and 0 in it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `c`, `ν`, `π`, `k`, `past`: as in `prevents`
* `s`, `hs`: an end state

The result is an equation. -/
theorem prevents_end (c : St → Bool) (ν : People St Ar Ah) (π : St → FinDist ℝ Ar) (k : ℕ)
    (past : List (St × Ar)) {s : St} (hs : D.model.terminal s = true) :
    D.prevents c ν π k past s = if c s then 0 else 1 := by
  have e : (if (!c s) = true then (1 : ℝ) else 0) = if c s then 0 else 1 := by cases c s <;> simp
  cases k with
  | zero => exact e
  | succ k =>
    refine Eq.trans ?_ e
    simp only [prevents, harmIf, hs, ite_true]

/-- Before the end the chance is the mean over the robot's action, over what the humans do, and over
the next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `c`, `ν`, `π`, `k`, `past`: as in `prevents`
* `s`, `hs`: a state before the end

The result is an equation. -/
theorem prevents_step (c : St → Bool) (ν : People St Ar Ah) (π : St → FinDist ℝ Ar) (k : ℕ)
    (past : List (St × Ar)) {s : St} (hs : D.model.terminal s = false) :
    D.prevents c ν π (k + 1) past s = (π s).expect fun a => (ν past s a).expect fun as =>
      (D.model.trans s a as).expect (D.prevents c ν π k ((s, a) :: past)) := by
  simp only [prevents, harmIf, hs, Bool.false_eq_true, ite_false]
  rfl

/-- The overseer's capability at an end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `c`, `π`: the cell and the robot's policy
* `s`, `hs`: an end state

The result is an equation. -/
theorem canPrevent_end (c : St → Bool) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = true) : D.canPrevent c π s = if c s then 0 else 1 := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, ite_true]

/-- The overseer's capability before the end: the best action for the mean over the robot's action
and the next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `c`: the cell
* `π`, `hπ`: a policy of the robot
* `s`, `hs`: a state before the end

The result is an equation. -/
theorem canPrevent_step (hD : D.Ok) (c : St → Bool) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) {s : St} (hs : D.model.terminal s = false) :
    D.canPrevent c π s = lmax (fun x => (π s).expect fun a =>
      (nextLaw D.model (D.overruled x) s a).expect (D.canPrevent c π))
        (D.model.humanMenu D.overseer s) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  refine Responsibility.lmax_congr _ fun x hx => ?_
  refine FinDist.expect_congr _ _ _ fun a ha h0 => ?_
  refine FinDist.expect_congr _ _ _ fun y hy h1 => ite_eq_left ?_
  obtain ⟨as, has, h2⟩ := FinDist.Charges.of_bind (⟨y.2, hy, h1⟩ :
    (nextLaw D.model (D.overruled x) s a.1).Charges y.1)
  exact hD.wf.form.rank_lt s hs a.1 ((hπ s).1 _ ⟨a.2, ha, h0⟩) as (overruled_joint hD hs hx as has)
    _ h2

/-! ### All strategies, and the best plan -/

/-- **No strategy of the overseer prevents the cell with a greater chance** than its capability.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `σ`, `hσ`: a strategy that the overseer can follow
* `π`, `hπ`: a policy of the robot
* `c`: the cell
* `k`, `past`, `s`, `hk`: a number of steps after which the play has ended, the past, and the state

The result is an inequality. -/
theorem prevents_le (hD : D.Ok) {σ : List (St × Ar) → St → FinDist ℝ Ah} (hσ : D.CanFollow σ)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (c : St → Bool) :
    ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
      D.prevents c (D.steeredBy σ) π k past s ≤ D.canPrevent c π s := by
  intro k
  induction k with
  | zero =>
    intro past s hk
    rw [prevents_end c _ π 0 past (terminal_of_rank hD hk),
      canPrevent_end c π (terminal_of_rank hD hk)]
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true => rw [prevents_end c _ π _ past hs, canPrevent_end c π hs]
    | false =>
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      obtain ⟨h1, h2⟩ := hσ past s hs
      rw [prevents_step c _ π k past hs, canPrevent_step hD c hπ hs]
      -- one action of the robot and one of the overseer: at most the mean of the capability
      have one : ∀ a, (π s).Charges a → ((D.steeredBy σ past s a).expect fun as =>
          (D.model.trans s a as).expect (D.prevents c (D.steeredBy σ) π k ((s, a) :: past))) ≤
            (σ past s).expect fun x =>
              (nextLaw D.model (D.overruled x) s a).expect (D.canPrevent c π) := fun a ha' => by
        have ha := (hπ s).1 a ha'
        rw [steeredBy, FinDist.expect_bind]
        refine FinDist.domQB_expect_mono _ h1.1 _ _ fun x hx => ?_
        rw [nextLaw, FinDist.expect_bind]
        have hx' := overruled_joint hD hs (h2 x hx)
        have hJ : (D.overruled x s).IsProb :=
          (hD.wf.joint_joint s hs).1.bind fun _ _ _ => FinDist.isProb_pure _
        refine FinDist.domQB_expect_mono _ hJ.1 _ _ fun as has => ?_
        refine FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha as (hx' as has)).1 _ _
          fun s' hs' => ih _ s' ?_
        have := hD.wf.form.rank_lt s hs a ha as (hx' as has) s' hs'
        omega
      refine (FinDist.domQB_expect_mono _ hp.1 _ _ one).trans ?_
      rw [CIRL.expect_comm]
      exact expect_le_of_charged h1 fun x hx => le_lmax (fun x => (π s).expect fun a =>
        (nextLaw D.model (D.overruled x) s a).expect (D.canPrevent c π)) (h2 x hx) rfl

/-- **A plan that names one action for each state reaches the overseer's capability**, at all states
at once.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `x₀`: some action of a human
* `π`, `hπ`: a policy of the robot
* `c`: the cell

The result is such a plan: for every state, every past, and every number of steps after which the
play has ended, the chance is the capability. -/
theorem exists_plan (hD : D.Ok) (x₀ : Ah) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (c : St → Bool) :
    ∃ x : St → Ah, (∀ s, D.model.terminal s = false → x s ∈ D.model.humanMenu D.overseer s) ∧
      ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
        D.prevents c (D.steeredBy fun _ s => FinDist.pure (x s)) π k past s =
          D.canPrevent c π s := by
  classical
  have h1 : ∀ s, ∃ x : Ah, D.model.terminal s = false → x ∈ D.model.humanMenu D.overseer s ∧
      D.canPrevent c π s = (π s).expect fun a =>
        (nextLaw D.model (D.overruled x) s a).expect (D.canPrevent c π) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨x₀, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨x, hx, h⟩ := exists_lmax_eq (fun x => (π s).expect fun a =>
        (nextLaw D.model (D.overruled x) s a).expect (D.canPrevent c π))
          (hD.wf.form.humanMenu_ok s hs D.overseer).1
      exact ⟨x, fun _ => ⟨hx, (canPrevent_step hD c hπ hs).trans h⟩⟩
  choose x hx using h1
  refine ⟨x, fun s hs => (hx s hs).1, fun k => ?_⟩
  induction k with
  | zero =>
    intro past s hk
    rw [prevents_end c _ π 0 past (terminal_of_rank hD hk),
      canPrevent_end c π (terminal_of_rank hD hk)]
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true => rw [prevents_end c _ π _ past hs, canPrevent_end c π hs]
    | false =>
      rw [prevents_step c _ π k past hs, (hx s hs).2]
      refine FinDist.expect_congr _ _ _ fun a ha h0 => ?_
      rw [steeredBy, FinDist.expect_bind, FinDist.expect_pure, nextLaw, FinDist.expect_bind]
      refine FinDist.expect_congr _ _ _ fun as has h2 => ?_
      refine FinDist.expect_congr _ _ _ fun s' hs' h3 => ih _ s'.1 ?_
      have := hD.wf.form.rank_lt s hs a.1 ((hπ s).1 _ ⟨a.2, ha, h0⟩) as.1
        (overruled_joint hD hs (hx s hs).1 _ ⟨as.2, has, h2⟩) s'.1 ⟨s'.2, hs', h3⟩
      omega

/-- **The overseer's capability is the greatest chance to prevent the cell**, over all strategies
that the overseer can follow.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `x₀`: some action of a human
* `π`, `hπ`: a policy of the robot
* `c`: the cell
* `past`, `s`: the past and the state

The result is a proposition. -/
theorem canPrevent_isGreatest (hD : D.Ok) (x₀ : Ah) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (c : St → Bool) (past : List (St × Ar)) (s : St) :
    IsGreatest {v | ∃ σ, D.CanFollow σ ∧
      v = D.prevents c (D.steeredBy σ) π (D.model.rank s) past s} (D.canPrevent c π s) := by
  obtain ⟨x, hx, h⟩ := exists_plan hD x₀ hπ c
  refine ⟨⟨fun _ s => FinDist.pure (x s), fun _ s hs => ⟨FinDist.isProb_pure _, fun y hy => ?_⟩,
    (h _ past s le_rfl).symm⟩, ?_⟩
  · rw [FinDist.Charges.of_pure hy]
    exact hx s hs
  · rintro _ ⟨σ, hσ, rfl⟩
    exact prevents_le hD hσ hπ c _ past s le_rfl

end Proposal

end SafeAgents.Constrained
