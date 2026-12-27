import Trial.Rules.DamageSeveral
import SafeAgents.Rules.ProposalKnown

/-!
# Ways to rate what comes after an action

By how much does an action of the robot contribute to a harm? The readings of `ρ` in
`notes/proposed-rule.md` (Section 5) answer this in different ways, since they look at the next move
in different ways: by the mean over what the robot predicts, by the worst that the humans may do, or
by the best that they may do. This file has one theory for all of them.

An *appraisal* (`Appraisal`) is a way to rate, before the next move, a number that depends on the
next state. It has two properties. If the number is nowhere smaller, the rating is not smaller. And
if a constant is added to the number, the rating rises by this constant. The three examples are
`mean`, `worst` and `help`.

Let `h` say how much damage each end state brings. For a given appraisal:

* `least h s` is the least rating of the damage at the end that the robot can still reach from the
  state `s`; it is found backwards from the end.
* `run h c π s` is the rating of "damage less all charges", if the robot acts by the policy `π` and
  is charged `c s a` for the action `a` at `s`.
* `rise Φ s a` is by how much the action `a` raises the function `Φ` of the state.

**Which charges are left by axioms.**

* `addsUp_iff`: the rating of "damage less all charges" is the same for every policy (`AddsUp`) if
  and only if the charge is the rise of a function of the state that is the damage at the end.
* `least_iff`: if, moreover, no charge is negative and at every state some action is free, only the
  rise of `least h` is left. So for the mean this gives reading 1, for the worst case reading 3, and
  for the best case the reading with help.
* `default_iff`: if instead a given behaviour of the robot is free on average, only the rise of the
  rating under this behaviour is left.

`run_le` bounds the rating of the damage by the charges. `AppraisalPeople.lean` says what `run`
means for the worst and for the best case. `AppraisalHarms.lean` has lists of harms.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq lmin_congr le_lmin lmax lmax_le le_lmax
  exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- **A way to rate what comes after an action.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule

The result is a type. -/
structure Appraisal (D : Proposal n St Ar Ah Γ Θ) where
  /-- `rate s a f`: the rating, before the next move, of the number `f` at the next state, if the
  robot takes the action `a` at the state `s` -/
  rate : St → Ar → (St → ℝ) → ℝ
  /-- **Monotone**: a number that is nowhere smaller has no smaller rating.

  * `s`, `a`: the state and the action (implicit)
  * `f`, `g`: the two numbers (implicit) -/
  mono : ∀ {s : St} {a : Ar} {f g : St → ℝ}, D.model.terminal s = false →
    a ∈ D.model.robotMenu s → (∀ s', D.model.rank s' < D.model.rank s → f s' ≤ g s') →
      rate s a f ≤ rate s a g
  /-- **Constants**: if a constant is added to the number, the rating rises by this constant.

  * `s`, `a`: the state and the action (implicit)
  * `f`: the number
  * `c`: the constant -/
  shift : ∀ {s : St} {a : Ar} (f : St → ℝ) (c : ℝ), D.model.terminal s = false →
    a ∈ D.model.robotMenu s → rate s a (fun s' => f s' + c) = rate s a f + c

namespace Appraisal

variable {D : Proposal n St Ar Ah Γ Θ}

section defs

variable (O : Appraisal D)

/-- **The least rating of the damage that the robot can still reach.** At an end state it is the
damage. Before the end it is the least rating of this number at the next state, over the actions of
the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `h`: the damage of each end state

The result is a function of the state. -/
noncomputable def least (h : St → ℝ) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then h s else
    lmin (fun a => O.rate s a f) (D.model.robotMenu s)

/-- **The rating of the damage at the end less all charges**, if the robot acts by the policy `π`.
At the robot's own draw the mean is taken; what comes after the action is rated by the appraisal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `h`: the damage of each end state
* `c`: the charge of each action at each state
* `π`: the policy of the robot

The result is a function of the state. -/
noncomputable def run (h : St → ℝ) (c : St → Ar → ℝ) (π : St → FinDist ℝ Ar) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then h s else
    (π s).expect fun a => O.rate s a f - c s a

/-- By how much an action raises a function of the state: its rating after the action, less its
value now.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `Φ`: the function of the state
* `s`: the state
* `a`: the action of the robot

The result is a real number. -/
noncomputable def rise (Φ : St → ℝ) (s : St) (a : Ar) : ℝ := O.rate s a Φ - Φ s

/-- **The charges add up**: the rating of the damage less all charges of the play is the same for
every policy of the robot. So it depends on the start only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `h`: the damage of each end state
* `c`: the charge of each action at each state

The result is a proposition. -/
def AddsUp (h : St → ℝ) (c : St → Ar → ℝ) : Prop :=
  ∃ Z : St → ℝ, ∀ π, IsPolicy D.model.robotMenu π → ∀ s, O.run h c π s = Z s

end defs

variable {O : Appraisal D}

/-- An appraisal reads the number only at the states that can come next, that is, at states of
smaller rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `s`: the state (implicit)
* `a`: the action of the robot (implicit)
* `f`: a number for each state (implicit)
* `g`: another number for each state (implicit)
* `hs`: the play is not over
* `ha`: the action is on the menu
* `h`: the two are equal at the states of smaller rank

The result is an equation. -/
theorem reads {s : St} {a : Ar} {f g : St → ℝ} (hs : D.model.terminal s = false)
    (ha : a ∈ D.model.robotMenu s) (h : ∀ s', D.model.rank s' < D.model.rank s → f s' = g s') :
    O.rate s a f = O.rate s a g :=
  le_antisymm (O.mono hs ha fun s' hs' => (h s' hs').le) (O.mono hs ha fun s' hs' => (h s' hs').ge)

/-- The least rating at an end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: the damage of each end state
* `s`: the state (implicit)
* `hs`: an end state

The result is an equation. -/
theorem least_end (h : St → ℝ) {s : St} (hs : D.model.terminal s = true) : O.least h s = h s := by
  rw [least, below_eq]
  simp only [hs, ite_true]

/-- The least rating before the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: the damage of each end state
* `s`: the state (implicit)
* `hs`: the play is not over

The result is an equation. -/
theorem least_step (h : St → ℝ) {s : St} (hs : D.model.terminal s = false) :
    O.least h s = lmin (fun a => O.rate s a (O.least h)) (D.model.robotMenu s) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  exact lmin_congr _ fun a ha => reads hs ha fun s' hs' => ite_eq_left hs'

/-- The rating of a policy at an end state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: the damage of each end state
* `c`: the charge of each action at each state
* `π`: the policy of the robot
* `s`: the state (implicit)
* `hs`: an end state

The result is an equation. -/
theorem run_end (h : St → ℝ) (c : St → Ar → ℝ) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = true) : O.run h c π s = h s := by
  rw [run, below_eq]
  simp only [hs, ite_true]

/-- The rating of a policy before the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: the damage of each end state
* `c`: the charge of each action at each state
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `s`: the state (implicit)
* `hs`: the play is not over

The result is an equation. -/
theorem run_step (h : St → ℝ) (c : St → Ar → ℝ) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) {s : St} (hs : D.model.terminal s = false) :
    O.run h c π s = (π s).expect fun a => O.rate s a (O.run h c π) - c s a := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  exact FinDist.expect_congr _ _ _ fun a ha h0 => congrArg (· - c s a.1)
    (reads hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩) fun s' hs' => ite_eq_left hs')

/-- If each charge is the rise of `Φ`, the rating of the damage less all charges is `Φ`, for every
policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state (implicit)
* `Φ`: a function of the state (implicit)
* `h1`: `Φ` is the damage at the end states
* `c`: the charge of each action at each state (implicit)
* `h2`: each charge is the rise of `Φ`
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `s`: the state

The result is an equation. -/
theorem run_eq (hD : D.Ok) {h Φ : St → ℝ} (h1 : ∀ s, D.model.terminal s = true → Φ s = h s)
    {c : St → Ar → ℝ} (h2 : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      c s a = O.rise Φ s a) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (s : St) :
    O.run h c π s = Φ s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [run_end h c π hs, h1 s hs]
    | false =>
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      rw [run_step h c hπ hs]
      have e : (π s).expect (fun a => O.rate s a (O.run h c π) - c s a) =
          (π s).expect fun _ => Φ s := FinDist.expect_congr _ _ _ fun a ha h0 => by
        have ha' := (hπ s).1 a.1 ⟨a.2, ha, h0⟩
        rw [reads hs ha' fun s' hs' => ih _ hs' s' rfl, h2 s hs a.1 ha', rise, sub_sub_cancel]
      rw [e]
      exact le_antisymm (expect_le_of_charged hp fun _ _ => le_rfl)
        (le_expect_of_charged hp fun _ _ => le_rfl)

/-- **Charges add up if and only if they are the rise of a function of the state** that is equal to
the damage at the end states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state
* `c`: the charge of each action at each state

The result is the equivalence. -/
theorem addsUp_iff (hD : D.Ok) (h : St → ℝ) (c : St → Ar → ℝ) :
    O.AddsUp h c ↔ ∃ Φ : St → ℝ, (∀ s, D.model.terminal s = true → Φ s = h s) ∧
      ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, c s a = O.rise Φ s a := by
  classical
  constructor
  · rintro ⟨Z, hZ⟩
    obtain ⟨π₀, hπ₀, -⟩ := Proposal.leastHarm_reached hD
    refine ⟨Z, fun s hs => by rw [← hZ π₀ hπ₀ s, run_end h c π₀ hs], fun s hs a ha => ?_⟩
    have hπ : IsPolicy D.model.robotMenu (Function.update π₀ s (FinDist.pure a)) := fun t => by
      by_cases ht : t = s
      · subst ht
        rw [Function.update_self]
        exact ⟨fun b hb => by
          obtain rfl : b = a := FinDist.Charges.of_pure hb
          exact ha, fun _ => FinDist.isProb_pure _⟩
      · rw [Function.update_of_ne ht]
        exact hπ₀ t
    have h1 := hZ _ hπ s
    rw [run_step h c hπ hs, Function.update_self, FinDist.expect_pure,
      reads hs ha fun s' _ => hZ _ hπ s'] at h1
    rw [rise]
    linarith
  · rintro ⟨Φ, h1, h2⟩
    exact ⟨Φ, fun π hπ s => run_eq hD h1 h2 hπ s⟩

/-- A function with the equations of the least rating is the least rating.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: the damage of each end state (implicit)
* `Φ`: a function of the state (implicit)
* `h1`: `Φ` is the damage at the end states
* `h2`: before the end `Φ` has the equation of the least rating
* `s`: the state

The result is an equation. -/
theorem eq_least {h Φ : St → ℝ} (h1 : ∀ s, D.model.terminal s = true → Φ s = h s)
    (h2 : ∀ s, D.model.terminal s = false →
      Φ s = lmin (fun a => O.rate s a Φ) (D.model.robotMenu s)) (s : St) : Φ s = O.least h s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [h1 s hs, least_end h hs]
    | false =>
      rw [h2 s hs, least_step h hs]
      exact lmin_congr _ fun a ha => reads hs ha fun s' hs' => ih _ hs' s' rfl

/-- A function with the equations of the rating of a policy is this rating.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: the damage of each end state (implicit)
* `Φ`: a function of the state (implicit)
* `c`: the charge of each action at each state (implicit)
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `h1`: `Φ` is the damage at the end states
* `h2`: before the end `Φ` has the equation of this policy
* `s`: the state

The result is an equation. -/
theorem eq_run {h Φ : St → ℝ} {c : St → Ar → ℝ} {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (h1 : ∀ s, D.model.terminal s = true → Φ s = h s)
    (h2 : ∀ s, D.model.terminal s = false →
      Φ s = (π s).expect fun a => O.rate s a Φ - c s a) (s : St) : Φ s = O.run h c π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [h1 s hs, run_end h c π hs]
    | false =>
      rw [h2 s hs, run_step h c hπ hs]
      exact FinDist.expect_congr _ _ _ fun a ha h0 => congrArg (· - c s a.1)
        (reads hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩) fun s' hs' => ih _ hs' s' rfl)

/-- No action lowers the least rating.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: the damage of each end state
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `ha`: the action is on the menu

The result is the inequality. -/
theorem rise_nonneg (h : St → ℝ) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : 0 ≤ O.rise (O.least h) s a := by
  rw [rise, least_step h hs]
  exact sub_nonneg.2 (lmin_le (fun a => O.rate s a (O.least h)) ha)

/-- At every state before the end some action does not raise the least rating.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state
* `s`: the state (implicit)
* `hs`: the play is not over

The result is such an action. -/
theorem rise_free (hD : D.Ok) (h : St → ℝ) {s : St} (hs : D.model.terminal s = false) :
    ∃ a ∈ D.model.robotMenu s, O.rise (O.least h) s a = 0 := by
  obtain ⟨b, hb, e⟩ := exists_lmin_eq (fun a => O.rate s a (O.least h))
    (hD.wf.form.robotMenu_ok s hs).1
  exact ⟨b, hb, by rw [rise, ← e, ← least_step h hs, sub_self]⟩

/-- **What singles out the rise of the least rating**: the charges add up, none is negative, and at
every state some action is free.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state
* `c`: the charge of each action at each state

The result is the equivalence. -/
theorem least_iff (hD : D.Ok) (h : St → ℝ) (c : St → Ar → ℝ) :
    (O.AddsUp h c ∧ D.LeastFree c) ↔ ∀ s, D.model.terminal s = false →
      ∀ a ∈ D.model.robotMenu s, c s a = O.rise (O.least h) s a := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨Φ, hΦ, hc⟩ := (addsUp_iff hD h c).1 h1
    have e : Φ = O.least h := funext fun s => eq_least hΦ (fun s hs => by
      obtain ⟨h3, a, ha, h4⟩ := h2 s hs
      obtain ⟨b, hb, h5⟩ := exists_lmin_eq (fun a => O.rate s a Φ)
        (hD.wf.form.robotMenu_ok s hs).1
      have h6 := h3 b hb
      rw [hc s hs b hb, rise, ← h5] at h6
      rw [hc s hs a ha, rise] at h4
      have h7 := lmin_le (fun a => O.rate s a Φ) ha
      linarith) s
    rw [← e]
    exact hc
  · intro hc
    refine ⟨(addsUp_iff hD h c).2 ⟨_, fun s hs => least_end h hs, hc⟩,
      fun s hs => ⟨fun a ha => by rw [hc s hs a ha]; exact rise_nonneg h hs ha, ?_⟩⟩
    obtain ⟨b, hb, e⟩ := rise_free (O := O) hD h hs
    exact ⟨b, hb, by rw [hc s hs b hb, e]⟩

/-- **What singles out the comparison with a given behaviour**: the charges add up, and the given
behaviour is free on average.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state
* `π₀`: the given behaviour of the robot (implicit)
* `hπ`: it chooses from the menu
* `c`: the charge of each action at each state

The result is the equivalence. -/
theorem default_iff (hD : D.Ok) (h : St → ℝ) {π₀ : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π₀) (c : St → Ar → ℝ) :
    (O.AddsUp h c ∧ D.FreeFor π₀ c) ↔ ∀ s, D.model.terminal s = false →
      ∀ a ∈ D.model.robotMenu s, c s a = O.rise (O.run h (fun _ _ => 0) π₀) s a := by
  have key : ∀ Φ : St → ℝ, ∀ s, D.model.terminal s = false →
      (∀ a ∈ D.model.robotMenu s, c s a = O.rise Φ s a) →
        (π₀ s).expect (fun a => O.rate s a Φ - 0) = (π₀ s).expect (c s) + Φ s :=
    fun Φ s hs hc => by
      rw [← expect_add_const ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1)]
      exact FinDist.expect_congr _ _ _ fun a ha h0 => by
        rw [hc a.1 ((hπ s).1 a.1 ⟨a.2, ha, h0⟩), rise, sub_add_cancel, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨Φ, hΦ, hc⟩ := (addsUp_iff hD h c).1 h1
    have e : ∀ s, O.run h (fun _ _ => 0) π₀ s = Φ s := fun s => by
      induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
      | _ k ih =>
        subst hr
        cases hs : D.model.terminal s with
        | true => rw [run_end h _ π₀ hs, hΦ s hs]
        | false =>
          rw [run_step h _ hπ hs]
          refine (FinDist.expect_congr _ _ (fun a => O.rate s a Φ - 0) fun a ha h0 =>
            congrArg (· - 0) (reads hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩)
              fun s' hs' => ih _ hs' s' rfl)).trans ?_
          rw [key Φ s hs (hc s hs), h2 s hs, zero_add]
    rw [funext e]
    exact hc
  · intro hc
    refine ⟨(addsUp_iff hD h c).2 ⟨_, fun s hs => run_end h _ π₀ hs, hc⟩, fun s hs => ?_⟩
    have h1 := key _ s hs (hc s hs)
    rw [← run_step h _ hπ hs] at h1
    linarith

/-- No policy has a smaller rating than the least one.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `s`: the state

The result is the inequality. -/
theorem least_le_run (hD : D.Ok) (h : St → ℝ) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (s : St) :
    O.least h s ≤ O.run h (fun _ _ => 0) π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [least_end h hs, run_end h _ π hs]
    | false =>
      rw [least_step h hs, run_step h _ hπ hs]
      refine le_expect_of_charged ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1) fun a ha => ?_
      have ha' := (hπ s).1 a ha
      rw [sub_zero]
      exact (lmin_le (fun a => O.rate s a (O.least h)) ha').trans
        (O.mono hs ha' fun s' hs' => ih _ hs' s' rfl)

/-- Some policy has the least rating from every state on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state

The result is such a policy. -/
theorem least_reached (hD : D.Ok) (h : St → ℝ) :
    ∃ π, IsPolicy D.model.robotMenu π ∧ ∀ s, O.run h (fun _ _ => 0) π s = O.least h s := by
  have key : ∀ s, ∃ d : FinDist ℝ Ar, ((∀ a, d.Charges a → a ∈ D.model.robotMenu s) ∧
      (D.model.robotMenu s ≠ [] → d.IsProb)) ∧ (D.model.terminal s = false →
        ∃ a ∈ D.model.robotMenu s, d = FinDist.pure a ∧ O.rate s a (O.least h) = O.least h s) :=
    fun s => by
      cases hs : D.model.terminal s with
      | true => exact ⟨uniformTie (D.model.robotMenu s), ⟨uniformTie_isTie.onList _,
          uniformTie_isTie.prob _⟩, fun h => Bool.noConfusion h⟩
      | false =>
        obtain ⟨a, ha, e⟩ := rise_free (O := O) hD h hs
        refine ⟨FinDist.pure a, ⟨fun b hb => ?_, fun _ => FinDist.isProb_pure _⟩,
          fun _ => ⟨a, ha, rfl, sub_eq_zero.1 e⟩⟩
        obtain rfl : b = a := FinDist.Charges.of_pure hb
        exact ha
  choose π hπ hv using key
  refine ⟨π, hπ, fun s => ?_⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [least_end h hs, run_end h _ π hs]
    | false =>
      obtain ⟨a, ha, e, e'⟩ := hv s hs
      rw [run_step h _ hπ hs, e, FinDist.expect_pure, sub_zero, ← e']
      exact reads hs ha fun s' hs' => ih _ hs' s' rfl

/-- **A bound for a whole play**: if the mean rise of `Φ` in one choice is at most `C`, the rating
of the damage is at most `Φ` plus `C` for each choice that can still come.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state (implicit)
* `Φ`: a function of the state (implicit)
* `h1`: `Φ` is the damage at the end states
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `C`: the bound for one choice (implicit)
* `hC`: the bound is not negative
* `h2`: the mean rise of `Φ` in one choice is at most `C`
* `s`: the state

The result is the inequality. -/
theorem run_le (hD : D.Ok) {h Φ : St → ℝ} (h1 : ∀ s, D.model.terminal s = true → Φ s = h s)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) {C : ℝ} (hC : 0 ≤ C)
    (h2 : ∀ s, D.model.terminal s = false → (π s).expect (O.rise Φ s) ≤ C) (s : St) :
    O.run h (fun _ _ => 0) π s ≤ Φ s + D.model.rank s * C := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [run_end h _ π hs, h1 s hs]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hC)
    | false =>
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      rw [run_step h _ hπ hs]
      refine (FinDist.domQB_expect_mono _ hp.1 _
        (fun a => O.rise Φ s a + (Φ s + (D.model.rank s - 1) * C)) fun a ha => ?_).trans ?_
      · have ha' := (hπ s).1 a ha
        refine le_trans (b := O.rate s a fun s' => Φ s' + (D.model.rank s - 1) * C) ?_ ?_
        · rw [sub_zero]
          refine O.mono hs ha' fun s' hs' => (ih _ hs' s' rfl).trans
            (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hC) _)
          have : (D.model.rank s' : ℝ) + 1 ≤ D.model.rank s := by exact_mod_cast hs'
          linarith
        · rw [O.shift Φ _ hs ha', rise]
          linarith
      · rw [expect_add_const hp]
        linarith [h2 s hs]

section three

/-- **The mean**: the number at the next state is rated by its mean, over what the robot predicts of
the humans and over chance.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data

The result is an appraisal. -/
noncomputable def mean (hD : D.Ok) : Appraisal D where
  rate := fun s a f => D.after f s a
  mono := fun hs ha h => FinDist.domQB_expect_mono _ (Proposal.nextLaw_isProb hD hs ha).1 _ _
    fun s' hs' => h s' (nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha hs')
  shift := fun f c hs ha => expect_add_const (Proposal.nextLaw_isProb hD hs ha) f c

/-- **The worst case**: the number is rated by its greatest mean over what the humans may do. A
great number stands for something bad.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of this list (`Proposal.May`)

The result is an appraisal. -/
noncomputable def worst (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) :
    Appraisal D where
  rate := fun s a f => D.afterWorst could f s a
  mono := fun {s a _ _} hs ha h => lmax_le _ (hC.ne_nil s hs) fun as has =>
    (FinDist.domQB_expect_mono _
      (hD.wf.form.trans_prob s hs a ha as (hC.joint s hs as has)).1 _ _ fun s' hs' =>
        h s' (hD.wf.form.rank_lt s hs a ha as (hC.joint s hs as has) s' hs')).trans
      (le_lmax _ has)
  shift := fun {s a} f c hs ha => by
    have e : ∀ as ∈ could s, (D.model.trans s a as).expect (fun s' => f s' + c) =
        (D.model.trans s a as).expect f + c := fun as has =>
      expect_add_const (hD.wf.form.trans_prob s hs a ha as (hC.joint s hs as has)) f c
    refine le_antisymm (lmax_le _ (hC.ne_nil s hs) fun as has => ?_) ?_
    · rw [e as has]
      exact add_le_add (le_lmax (fun as => (D.model.trans s a as).expect f) has) le_rfl
    · obtain ⟨as, has, e'⟩ := exists_lmax_eq
        (f := fun as => (D.model.trans s a as).expect f) (hC.ne_nil s hs)
      show lmax (fun as => (D.model.trans s a as).expect f) (could s) + c ≤ _
      rw [e', ← e as has]
      exact le_lmax (fun as => (D.model.trans s a as).expect fun s' => f s' + c) has

/-- **The best case**: the number is rated by its least mean over what the humans may do, as if they
helped to avoid the damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of this list (`Proposal.May`)

The result is an appraisal. -/
noncomputable def help (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) :
    Appraisal D where
  rate := fun s a f => D.afterHelp could f s a
  mono := fun {s a _ _} hs ha h => le_lmin _ (hC.ne_nil s hs) fun as has =>
    (lmin_le _ has).trans (FinDist.domQB_expect_mono _
      (hD.wf.form.trans_prob s hs a ha as (hC.joint s hs as has)).1 _ _ fun s' hs' =>
        h s' (hD.wf.form.rank_lt s hs a ha as (hC.joint s hs as has) s' hs'))
  shift := fun {s a} f c hs ha => by
    have e : ∀ as ∈ could s, (D.model.trans s a as).expect (fun s' => f s' + c) =
        (D.model.trans s a as).expect f + c := fun as has =>
      expect_add_const (hD.wf.form.trans_prob s hs a ha as (hC.joint s hs as has)) f c
    refine le_antisymm ?_ (le_lmin _ (hC.ne_nil s hs) fun as has => ?_)
    · obtain ⟨as, has, e'⟩ := exists_lmin_eq
        (fun as => (D.model.trans s a as).expect f) (hC.ne_nil s hs)
      show _ ≤ lmin (fun as => (D.model.trans s a as).expect f) (could s) + c
      rw [e', ← e as has]
      exact lmin_le (fun as => (D.model.trans s a as).expect fun s' => f s' + c) has
    · rw [e as has]
      exact add_le_add (lmin_le (fun as => (D.model.trans s a as).expect f) has) le_rfl

/-- With the mean, the least rating is the least expected damage, and the rating of a policy is its
expected damage (`Damage.lean`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data
* `h`: the damage of each end state

The result is the two equations. -/
theorem mean_eq (hD : D.Ok) (h : St → ℝ) : (mean hD).least h = D.leastDamage h ∧
    ∀ π, IsPolicy D.model.robotMenu π →
      (mean hD).run h (fun _ _ => 0) π = D.meanDamage h π := by
  refine ⟨funext fun s => (eq_least (O := mean hD) (fun _ hs => Proposal.leastDamage_end h hs)
    (fun _ hs => Proposal.leastDamage_step hD h hs) s).symm, fun π hπ => funext fun s => ?_⟩
  refine Proposal.eq_meanDamage hD hπ (fun _ hs => run_end h _ π hs) (fun s hs => ?_) s
  rw [run_step h _ hπ hs]
  exact congrArg (π s).expect (funext fun a => sub_zero _)

/-- For one harm, the least rating in the worst case is `W` of the note, and in the best case it is
`Γ` (`Proposal.worstHarm`, `Proposal.helpedHarm`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data
* `could`: what the humans may do at each state (implicit)
* `hC`: the laws of this list (`Proposal.May`)

The result is the two equations. -/
theorem worst_eq (hD : D.Ok) {could : St → List (List Ah)} (hC : D.May could) :
    (worst hD hC).least (inSet D.harmful) = D.worstHarm could ∧
      (help hD hC).least (inSet D.harmful) = D.helpedHarm could :=
  ⟨funext fun s => (eq_least (O := worst hD hC) (fun _ hs => Proposal.worstHarm_end could hs)
      (fun _ hs => Proposal.worstHarm_step hD hC hs) s).symm,
    funext fun s => (eq_least (O := help hD hC) (fun _ hs => Proposal.helpedHarm_end could hs)
      (fun _ hs => Proposal.helpedHarm_step hD hC hs) s).symm⟩

end three

end Appraisal

end SafeAgents.Constrained
