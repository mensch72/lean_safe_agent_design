import Trial.Rules.Promise
import SafeAgents.Rules.ProposalLocal

/-!
# Promises that are read off the model: a fraction of the best chance

A promise (`Trial/Rules/Promise.lean`) needs a number for every state that can be handed on. This
file makes such numbers out of the model alone, before anything is known about how the robot will
act.

Take for every state a list `act s` of actions, for example those that do no harm. The **best
chance** `B(s)` (`Proposal.bestChance`) is the greatest chance that the principal attains the goal
if the robot takes only actions of these lists. It is computed backwards from the end:

    B = 1 in the goal,  B = 0 at the other ends,  B(s) = γ·max over a in act s of E[B(s') ∣ s, a].

* `chance_le_best`, `exists_best`: `B(s)` is the greatest chance over all policies that use only
  these actions, and one policy reaches it at every state.
* **`best_kept`**: let the level be a fraction `θ` of the best level, `y(s) = θ·max_a E[B(s') ∣ s,
  a]`, and let the listed actions cost at most `e` on the other parts of the rule. Then under the
  rule the principal's chance is at least `θ·B(s) − k·(γ + … + γ^r)`, `k` as in `Promise.kept`.
* `Promise.le_best`: no promise is greater than the best chance over all actions of the menus. So
  the best chance is the greatest promise.
* `ExactPromise.exists_policy`: an exact promise is the chance that one fixed way to act gives.

The level here is the same fraction of what is possible at every state. Other ways to hand a level
on after luck are in `Trial/Rules/PromiseLuck.lean`.

**Where this is weak.** The list of actions must not cost much on the other parts, and that is asked
of the policy that results, not of the model. Harm that is measured against the best the robot can
do (`harmLeast`) and lists of actions that never raise the chance of harm need no such look ahead.
-/

namespace SafeAgents.Constrained

open Responsibility

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

/-! ### The best chance -/

/-- **The best chance** that the principal attains the goal if the robot takes only the listed
actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data, read for the model, the principal and the discount factor
* `act`: the listed actions at each state
* `g`: the goal

The result is a number for every state. -/
noncomputable def bestChance (D : Proposal n St Ar Ah Γ Θ) (act : St → List Ar) (g : Γ) : St → ℝ :=
  below D.model.rank fun s later =>
    if D.model.target g s then 1 else if D.model.terminal s then 0 else
      D.patience * lmax (fun a =>
        (nextLaw D.model (D.model.cond D.principal g) s a).expect later) (act s)

/-- **The best level**: the greatest chance after an action of the list, if only listed actions are
taken later.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data, read for the model, the principal and the discount factor
* `act`: the listed actions at each state
* `g`: the goal
* `s`: the state

The result is `max over a in act s of E[B(s') ∣ s, a]`. -/
noncomputable def bestLevel (D : Proposal n St Ar Ah Γ Θ) (act : St → List Ar) (g : Γ) (s : St) :
    ℝ := lmax (fun a => (nextLaw D.model (D.model.cond D.principal g) s a).expect
      (D.bestChance act g)) (act s)

/-- **Lists of actions that can be used**: at every state that is not terminal, some actions of the
menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data, read for the menus and the terminal states
* `act`: the listed actions at each state

The result is a proposition. -/
structure UsesOnly (D : Proposal n St Ar Ah Γ Θ) (act : St → List Ar) : Prop where
  /-- there is an action to take

  * `s`: the state -/
  ne_nil : ∀ s, D.model.terminal s = false → act s ≠ []
  /-- every listed action is on the menu

  * `s`, `a`: the state and the action -/
  mem : ∀ s, D.model.terminal s = false → ∀ a ∈ act s, a ∈ D.model.robotMenu s

variable {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}
  {act : St → List Ar}

/-- the menus themselves can be used.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws

The result is that the menus are lists as asked for. -/
theorem usesOnly_menu (hD : D.Ok) : D.UsesOnly D.model.robotMenu :=
  ⟨fun s hs => (hD.wf.form.robotMenu_ok s hs).1, fun _ _ _ h => h⟩

/-- where the goal is attained the best chance is 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `act`: the data and the listed actions (implicit)
* `g`: the goal (implicit)
* `s`, `ht`: a state in the goal

The result is the equation. -/
theorem bestChance_target {g : Γ} {s : St} (ht : D.model.target g s = true) :
    D.bestChance act g s = 1 := by
  rw [bestChance, below_eq]
  exact ite_eq_left ht

/-- where the play has ended without the goal the best chance is 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `act`: the data and the listed actions (implicit)
* `g`: the goal (implicit)
* `s`, `hs`, `ht`: a terminal state outside the goal

The result is the equation. -/
theorem bestChance_ended {g : Γ} {s : St} (hs : D.model.terminal s = true)
    (ht : D.model.target g s = false) : D.bestChance act g s = 0 := by
  rw [bestChance, below_eq]
  simp only [hs, ht, Bool.false_eq_true, ite_true, ite_false]

/-- elsewhere the best chance is the discounted best level.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `act`, `hact`: the listed actions, of the menus
* `g`, `hg`: a goal of the principal
* `s`, `hs`, `ht`: a state that is neither terminal nor in the goal

The result is `B(s) = γ·max over a in act s of E[B(s') ∣ s, a]`. -/
theorem bestChance_step (hD : D.Ok) (hact : D.UsesOnly act) {g : Γ}
    (hg : g ∈ D.model.goals D.principal) {s : St} (hs : D.model.terminal s = false)
    (ht : D.model.target g s = false) :
    D.bestChance act g s = D.patience * D.bestLevel act g s := by
  rw [bestChance, below_eq]
  simp only [hs, ht, Bool.false_eq_true, ite_false]
  refine congrArg (D.patience * ·) (lmax_congr _ fun a ha => ?_)
  refine nextLaw_congr hD.wf hs (hD.wf.cond_joint _ _ hg s hs).2 (hact.mem s hs a ha) fun s' h => ?_
  exact ite_eq_left h

/-- the best chance lies between 0 and 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `act`, `hact`: the listed actions, of the menus
* `h0`, `h1`: the discount factor lies between 0 and 1
* `g`, `hg`: a goal of the principal
* `s`: the state

The result is both inequalities. -/
theorem bestChance_range (hD : D.Ok) (hact : D.UsesOnly act) (h0 : 0 ≤ D.patience)
    (h1 : D.patience ≤ 1) {g : Γ} (hg : g ∈ D.model.goals D.principal) (s : St) :
    0 ≤ D.bestChance act g s ∧ D.bestChance act g s ≤ 1 := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ r ih =>
    subst hr
    cases ht : D.model.target g s with
    | true => rw [bestChance_target ht]; exact ⟨zero_le_one, le_rfl⟩
    | false =>
      cases hs : D.model.terminal s with
      | true => rw [bestChance_ended hs ht]; exact ⟨le_rfl, zero_le_one⟩
      | false =>
        rw [bestChance_step hD hact hg hs ht, bestLevel]
        obtain ⟨a, ha, e⟩ := exists_lmax_eq (fun a =>
          (nextLaw D.model (D.model.cond D.principal g) s a).expect (D.bestChance act g))
          (hact.ne_nil s hs)
        obtain ⟨hP, hlt⟩ := next_given hD hg hs (hact.mem s hs a ha)
        have h2 := le_expect_of_charged hP fun s' h => (ih _ (hlt s' h) s' rfl).1
        have h3 := expect_le_of_charged hP fun s' h => (ih _ (hlt s' h) s' rfl).2
        rw [e]
        exact ⟨mul_nonneg h0 h2, (mul_le_of_le_one_left h2 h1).trans h3⟩

/-- **No policy that takes only listed actions does better than the best chance.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `act`, `hact`: the listed actions, of the menus
* `h0`: the discount factor is not negative
* `g`, `hg`: a goal of the principal
* `π`, `hπ`: a policy of the robot
* `hπa`: at states that are not terminal it takes only listed actions
* `s`: the state

The result is `C(s) ≤ B(s)`. -/
theorem chance_le_best (hD : D.Ok) (hact : D.UsesOnly act) (h0 : 0 ≤ D.patience) {g : Γ}
    (hg : g ∈ D.model.goals D.principal) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π)
    (hπa : ∀ s, D.model.terminal s = false → ∀ a, (π s).Charges a → a ∈ act s) (s : St) :
    (paperC D.patience).val D.model π D.principal g s ≤ D.bestChance act g s := by
  have hA : Adm (roundDomain ℝ) D.model π := ⟨hD.wf, hπ⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ r ih =>
    subst hr
    cases ht : D.model.target g s with
    | true => rw [bestChance_target ht, paperC_target hA hg ht]
    | false =>
      cases hs : D.model.terminal s with
      | true => rw [bestChance_ended hs ht, paperC_terminal hs ht]
      | false =>
        rw [bestChance_step hD hact hg hs ht, paperC_step hA hg hs ht]
        refine mul_le_mul_of_nonneg_left ?_ h0
        show ((π s).bind fun a => nextLaw D.model (D.model.cond D.principal g) s a).expect _ ≤ _
        rw [FinDist.expect_bind]
        refine expect_le_of_charged ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1) fun a ha => ?_
        have hm := hπa s hs a ha
        obtain ⟨hP, hlt⟩ := next_given hD hg hs (hact.mem s hs a hm)
        exact (FinDist.domQB_expect_mono _ hP.1 _ _ fun s' h => ih _ (hlt s' h) s' rfl).trans
          (le_lmax _ hm rfl)

/-- a policy that takes a given action surely, and what it gives.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h0`: the discount factor is not negative
* `g`, `hg`: a goal of the principal
* `pick`, `hpick`: an action of the menu for every state that is not terminal
* `y`: a number for every state
* `h1`, `h2`: it is 1 in the goal, and 0 at the other ends
* `h3`: elsewhere it is the discounted mean after the picked action

The result: some policy takes the picked actions surely, and its chance is `y` at every state. -/
theorem exists_sure_policy (hD : D.Ok) {g : Γ} (hg : g ∈ D.model.goals D.principal)
    {pick : St → Ar} (hpick : ∀ s, D.model.terminal s = false → pick s ∈ D.model.robotMenu s)
    {y : St → ℝ} (h1 : ∀ s, D.model.target g s = true → y s = 1)
    (h2 : ∀ s, D.model.terminal s = true → D.model.target g s = false → y s = 0)
    (h3 : ∀ s, D.model.terminal s = false → D.model.target g s = false → y s = D.patience *
      (nextLaw D.model (D.model.cond D.principal g) s (pick s)).expect y) :
    ∃ π : St → FinDist ℝ Ar, IsPolicy D.model.robotMenu π ∧
      (∀ s, D.model.terminal s = false → π s = FinDist.pure (pick s)) ∧
      ∀ s, (paperC D.patience).val D.model π D.principal g s = y s := by
  classical
  -- at terminal states any action of the menu, if there is one
  have hd : ∀ s, ∃ d : FinDist ℝ Ar, (∀ a, d.Charges a → a ∈ D.model.robotMenu s) ∧
      (D.model.robotMenu s ≠ [] → d.IsProb) ∧
      (D.model.terminal s = false → d = FinDist.pure (pick s)) := by
    intro s
    cases hs : D.model.terminal s with
    | false =>
      exact ⟨FinDist.pure (pick s), fun a ha => ha.of_pure ▸ hpick s hs,
        fun _ => FinDist.isProb_pure _, fun _ => rfl⟩
    | true =>
      by_cases hm : D.model.robotMenu s = []
      · refine ⟨⟨[]⟩, fun a ⟨w, hw, _⟩ => ?_, fun h => absurd hm h, fun h => ?_⟩
        · exact absurd hw List.not_mem_nil
        · exact absurd h Bool.noConfusion
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hm
        exact ⟨FinDist.pure a, fun c hc => hc.of_pure ▸ ha, fun _ => FinDist.isProb_pure _,
          fun h => absurd h Bool.noConfusion⟩
  choose π hπ1 hπ2 hπ3 using hd
  have hπ : IsPolicy D.model.robotMenu π := fun s => ⟨hπ1 s, hπ2 s⟩
  have hA : Adm (roundDomain ℝ) D.model π := ⟨hD.wf, hπ⟩
  refine ⟨π, hπ, hπ3, fun s => ?_⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ r ih =>
    subst hr
    cases ht : D.model.target g s with
    | true => rw [paperC_target hA hg ht, h1 s ht]
    | false =>
      cases hs : D.model.terminal s with
      | true => rw [paperC_terminal hs ht, h2 s hs ht]
      | false =>
        rw [paperC_step hA hg hs ht, h3 s hs ht]
        refine congrArg (D.patience * ·) ?_
        show ((π s).bind fun a => nextLaw D.model (D.model.cond D.principal g) s a).expect _ = _
        rw [FinDist.expect_bind, hπ3 s hs, FinDist.expect_pure]
        obtain ⟨-, hlt⟩ := next_given hD hg hs (hpick s hs)
        exact FinDist.expect_congr _ _ _ fun x hx h0 =>
          ih _ (hlt x.1 ⟨x.2, hx, h0⟩) x.1 rfl

/-- **One policy that takes only listed actions reaches the best chance at every state.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `act`, `hact`: the listed actions, of the menus
* `g`, `hg`: a goal of the principal

The result is such a policy. -/
theorem exists_best (hD : D.Ok) (hact : D.UsesOnly act) {g : Γ}
    (hg : g ∈ D.model.goals D.principal) : ∃ π : St → FinDist ℝ Ar,
      IsPolicy D.model.robotMenu π ∧
      (∀ s, D.model.terminal s = false → ∀ a, (π s).Charges a → a ∈ act s) ∧
      ∀ s, (paperC D.patience).val D.model π D.principal g s = D.bestChance act g s := by
  classical
  have h : ∀ s, ∃ a : Option Ar, D.model.terminal s = false → ∃ c ∈ act s, a = some c ∧
      D.bestLevel act g s = (nextLaw D.model (D.model.cond D.principal g) s c).expect
        (D.bestChance act g) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨none, fun h => absurd h Bool.noConfusion⟩
    | false =>
      obtain ⟨c, hc, e⟩ := exists_lmax_eq (fun a =>
        (nextLaw D.model (D.model.cond D.principal g) s a).expect (D.bestChance act g))
        (hact.ne_nil s hs)
      exact ⟨some c, fun _ => ⟨c, hc, rfl, e⟩⟩
  by_cases hne : Nonempty Ar
  · obtain ⟨a₀⟩ := hne
    choose f hf using h
    have hf' : ∀ s, D.model.terminal s = false → (f s).getD a₀ ∈ act s ∧ D.bestLevel act g s =
        (nextLaw D.model (D.model.cond D.principal g) s ((f s).getD a₀)).expect
          (D.bestChance act g) := fun s hs => by
      obtain ⟨c, hc, e, e'⟩ := hf s hs
      rw [e]
      exact ⟨hc, e'⟩
    obtain ⟨π, h1, h2, h3⟩ := exists_sure_policy hD hg (pick := fun s => (f s).getD a₀)
      (y := D.bestChance act g) (fun s hs => hact.mem s hs _ (hf' s hs).1)
      (fun s ht => bestChance_target ht) (fun s hs ht => bestChance_ended hs ht)
      fun s hs ht => (bestChance_step hD hact hg hs ht).trans
        (congrArg (D.patience * ·) (hf' s hs).2)
    exact ⟨π, h1, fun s hs a ha => by
      rw [h2 s hs] at ha
      exact ha.of_pure ▸ (hf' s hs).1, h3⟩
  · -- without actions every state is terminal
    have hT : ∀ s, D.model.terminal s = true := fun s => by
      cases hs : D.model.terminal s with
      | true => rfl
      | false =>
        obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil _ (hact.ne_nil s hs)
        exact absurd ⟨a⟩ hne
    have hM : ∀ s, D.model.robotMenu s = [] := fun s =>
      List.eq_nil_iff_forall_not_mem.2 fun a _ => hne ⟨a⟩
    have hπ : IsPolicy D.model.robotMenu (fun _ => (⟨[]⟩ : FinDist ℝ Ar)) := fun s =>
      ⟨fun a _ => absurd ⟨a⟩ hne, fun h => absurd (hM s) h⟩
    refine ⟨fun _ => ⟨[]⟩, hπ, fun s hs => absurd (hT s) (by rw [hs]; exact Bool.noConfusion),
      fun s => ?_⟩
    cases ht : D.model.target g s with
    | true => rw [bestChance_target ht, paperC_target ⟨hD.wf, hπ⟩ hg ht]
    | false => rw [bestChance_ended (hT s) ht, paperC_terminal (hT s) ht]

/-! ### The promise of a fraction -/

/-- **A fraction of the best chance is a promise.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `b`, `v`: the strengths and the versions (implicit)
* `act`, `hact`: the listed actions, of the menus
* `h0`, `h1`: the discount factor lies between 0 and 1
* `g`, `hg`: a goal of the principal
* `θ`, `hθ`: the fraction, at most 1
* `π`: the robot's policy
* `hgoal`: where something is promised, the present goal is this goal
* `hy`: the level of the rule is the fraction of the best level
* `U`, `hU`: no listed action forgoes more than `U` units of assistance
* `e`, `ho`: the listed actions cost at most `e` on the other parts
* `N`, `hN`: a bound of the number of actions

The result is the promise `θ·B`. -/
theorem best_promise (hD : D.Ok) (hact : D.UsesOnly act) (h0 : 0 ≤ D.patience)
    (h1 : D.patience ≤ 1) {g : Γ} (hg : g ∈ D.model.goals D.principal) {θ : ℝ} (hθ : θ ≤ 1)
    {π : St → FinDist ℝ Ar}
    (hgoal : ∀ s, D.model.terminal s = false → D.model.target g s = false →
      0 < θ * D.bestChance act g s → D.goal s = g)
    (hy : ∀ s, D.model.terminal s = false → D.model.target g s = false →
      D.enough s = θ * D.bestLevel act g s) {U : ℝ}
    (hU : ∀ s, D.model.terminal s = false → ∀ a ∈ act s, ∀ c ∈ D.model.robotMenu s,
      D.assist π s c - D.assist π s a ≤ U) {e : ℝ}
    (ho : ∀ s, D.model.terminal s = false → ∀ a ∈ act s, D.otherCost b v π s a ≤ e) {N : ℕ}
    (hN : ∀ s, D.model.terminal s = false → (D.model.robotMenu s).length ≤ N) :
    D.Promise b v π g U e N fun s => θ * D.bestChance act g s where
  goal_mem := hg
  target := fun s ht => (mul_le_of_le_one_left (bestChance_range hD hact h0 h1 hg s).1 hθ).trans
    (bestChance_range hD hact h0 h1 hg s).2
  ended := fun s hs ht => by rw [bestChance_ended hs ht, mul_zero]
  step := fun s hs ht hpos => by
    obtain ⟨a, ha, e'⟩ := exists_lmax_eq (fun a =>
      (nextLaw D.model (D.model.cond D.principal g) s a).expect (D.bestChance act g))
      (hact.ne_nil s hs)
    refine ⟨hgoal s hs ht hpos, le_of_eq ?_, hN s hs, a, hact.mem s hs a ha, le_of_eq ?_,
      ho s hs a ha, hU s hs a ha⟩
    · rw [bestChance_step hD hact hg hs ht, hy s hs ht]
      ring
    · rw [hy s hs ht, FinDist.expect_const_mul]
      exact congrArg (θ * ·) e'

/-- **The rule gives a fraction of the best chance, up to a known loss.** The level of the rule
reads only the model: it is the fraction `θ` of the best level with the listed actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`: the behaviour follows the rule, and no strength is negative
* `act`, `hact`: the listed actions, of the menus
* `h0`, `h1`: the discount factor lies between 0 and 1
* `hb`: the strength for the present goal is positive
* `g`, `hg`: a goal of the principal
* `θ`, `hθ`: the fraction, at most 1
* `hgoal`: where something is promised, the present goal is this goal
* `hy`: the level of the rule is the fraction of the best level
* `U`, `hU0`, `hU`: no listed action forgoes more than `U` units of assistance, `0 ≤ U`
* `e`, `he`, `ho`: the listed actions cost at most `e` on the other parts, `0 ≤ e`
* `N`, `hN0`, `hN`: a bound of the number of actions, at least 1
* `s`: the state

The result is `θ·B(s) − (α·U + log N + e)/b_G · (γ + γ² + … + γ^r) ≤ C(s)`, `r` the rank. -/
theorem best_kept (hH : D.Held b v p) (hact : D.UsesOnly act) (h0 : 0 ≤ D.patience)
    (h1 : D.patience ≤ 1) (hb : 0 < b.aspire) {g : Γ} (hg : g ∈ D.model.goals D.principal) {θ : ℝ}
    (hθ : θ ≤ 1)
    (hgoal : ∀ s, D.model.terminal s = false → D.model.target g s = false →
      0 < θ * D.bestChance act g s → D.goal s = g)
    (hy : ∀ s, D.model.terminal s = false → D.model.target g s = false →
      D.enough s = θ * D.bestLevel act g s) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ s, D.model.terminal s = false → ∀ a ∈ act s, ∀ c ∈ D.model.robotMenu s,
      D.assist (D.policy p) s c - D.assist (D.policy p) s a ≤ U) {e : ℝ} (he : 0 ≤ e)
    (ho : ∀ s, D.model.terminal s = false → ∀ a ∈ act s, D.otherCost b v (D.policy p) s a ≤ e)
    {N : ℕ} (hN0 : 1 ≤ N) (hN : ∀ s, D.model.terminal s = false →
      (D.model.robotMenu s).length ≤ N) (s : St) :
    θ * D.bestChance act g s -
        (b.alpha * U + Real.log N + e) / b.aspire * discCount D.patience (D.model.rank s) ≤
      (paperC D.patience).val D.model (D.policy p) D.principal g s :=
  Promise.kept hH h0 hb hU0 he hN0
    (best_promise hH.ok hact h0 h1 hg hθ hgoal hy hU ho hN) s

/-! ### What can be promised at all -/

/-- **No promise is greater than the best chance** over all actions of the menus.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `b`, `v`: the strengths and the versions (implicit)
* `h0`, `h1`: the discount factor lies between 0 and 1
* `π`, `g`, `U`, `e`, `N`: the policy, the goal and the bounds (implicit)
* `y`, `hY`: a promise
* `s`: the state

The result is `y(s) ≤ B(s)`. -/
theorem Promise.le_best (hD : D.Ok) (h0 : 0 ≤ D.patience) (h1 : D.patience ≤ 1)
    {π : St → FinDist ℝ Ar} {g : Γ} {U e : ℝ} {N : ℕ} {y : St → ℝ}
    (hY : D.Promise b v π g U e N y) (s : St) : y s ≤ D.bestChance D.model.robotMenu g s := by
  have hg := hY.goal_mem
  have hact := usesOnly_menu hD
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ r ih =>
    subst hr
    cases ht : D.model.target g s with
    | true => rw [bestChance_target ht]; exact hY.target s ht
    | false =>
      cases hs : D.model.terminal s with
      | true => rw [bestChance_ended hs ht]; exact hY.ended s hs ht
      | false =>
        rcases le_or_gt (y s) 0 with h | h
        · exact h.trans (bestChance_range hD hact h0 h1 hg s).1
        obtain ⟨-, h2, -, a, ha, h3, -⟩ := hY.step s hs ht h
        obtain ⟨hP, hlt⟩ := next_given hD hg hs ha
        rw [bestChance_step hD hact hg hs ht]
        refine h2.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) h0)
        exact (FinDist.domQB_expect_mono _ hP.1 _ _ fun s' h' => ih _ (hlt s' h') s' rfl).trans
          (le_lmax _ ha rfl)

/-- **An exact promise is the chance that one fixed way to act gives.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `b`, `v`: the strengths and the versions (implicit)
* `[Nonempty Ar]`: the robot has actions
* `π`, `g`, `U`, `e`, `N`: the policy, the goal and the bounds (implicit)
* `y`, `hY`: an exact promise

The result: some policy that takes one action surely at each state that is not terminal gives the
principal the chance `y(s)` at every state. -/
theorem ExactPromise.exists_policy [Nonempty Ar] (hD : D.Ok) {π : St → FinDist ℝ Ar} {g : Γ}
    {U e : ℝ} {N : ℕ} {y : St → ℝ} (hY : D.ExactPromise b v π g U e N y) :
    ∃ σ : St → FinDist ℝ Ar, IsPolicy D.model.robotMenu σ ∧
      (∀ s, D.model.terminal s = false → ∃ a, σ s = FinDist.pure a) ∧
      ∀ s, (paperC D.patience).val D.model σ D.principal g s = y s := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty Ar›
  have h : ∀ s, ∃ a : Ar, D.model.terminal s = false → a ∈ D.model.robotMenu s ∧
      (D.model.target g s = false → y s = D.patience *
        (nextLaw D.model (D.model.cond D.principal g) s a).expect y) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨a₀, fun h => absurd h Bool.noConfusion⟩
    | false =>
      cases ht : D.model.target g s with
      | true =>
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
        exact ⟨a, fun _ => ⟨ha, fun h => absurd h Bool.noConfusion⟩⟩
      | false =>
        obtain ⟨-, h2, -, a, ha, h3, -⟩ := hY.step s hs ht
        exact ⟨a, fun _ => ⟨ha, fun _ => by rw [h2, h3]⟩⟩
  choose pick hpick using h
  obtain ⟨σ, h1, h2, h3⟩ := exists_sure_policy hD hY.goal_mem (fun s hs => (hpick s hs).1)
    hY.target hY.ended fun s hs ht => (hpick s hs).2 ht
  exact ⟨σ, h1, fun s hs => ⟨_, h2 s hs⟩, h3⟩

end Proposal

end SafeAgents.Constrained
