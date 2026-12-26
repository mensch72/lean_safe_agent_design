import Trial.Rules.ProposalBounds

/-!
# What the robot is charged with for a harm: the axioms behind the first reading (trial)

`Trial/Rules/Proposal.lean` has several readings of the robot's contribution to a harm. The first
one (`harmLeast`) is the rise of the least probability of harm that the robot can still reach. This
file says which axioms single it out, and what other measures one gets if an axiom is changed.

**Damage.** Instead of one set of harmful end states take a number `h(s)` for each end state `s`,
the *damage*. A set of harmful end states is the damage that is 1 in the set and 0 outside. Several
harms of different weight are a damage as well (`Trial/Rules/DamageSeveral.lean`).

**Charge.** A charge is a number `c(s,a)` for each state and action: what the robot is charged with
if it takes `a` at `s`. Three axioms on it:

* `AddsUp h c`: whatever policy the robot follows, its charges add up, on average over the plays, to
  the expected damage less a number that depends on the start state only.
* `LeastFree c`: at every state no charge is negative, and some action is free.
* `FreeFor π₀ c`: at every state the charge of what a given policy `π₀` does is 0 on average.

**Results**, for every damage `h`:

* **`addsUp_iff`**: a charge adds up if and only if it is the expected rise `E[Φ(s')|s,a] − Φ(s)` of
  some function `Φ` of the state that is equal to the damage at the end states.
* **`least_iff`**: a charge adds up and is least free if and only if it is the rise of the least
  expected damage that the robot can still reach (`leastDamage`). For one harm this is the first
  reading (`harmLeast_eq`).
* **`default_iff`**: a charge adds up and is free for `π₀` if and only if it is the rise of the
  expected damage if the robot goes on with `π₀` (`meanDamage`).

So the readings differ in one axiom: with which behaviour is the robot compared, the best that it
could still do, or a given one? Nothing is chosen here.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq lmin_congr)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

/-! ### The quantities -/

section defs

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **The least expected damage that the robot can still reach** by its later choices.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `h`: the damage; only its values at the end states are read

The result is a function of the state: the damage at the end, before the least value over the
robot's actions of the expected value at the next state. -/
noncomputable def leastDamage (h : St → ℝ) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then h s else
    lmin (D.after f s) (D.model.robotMenu s)

/-- **The expected damage if the robot follows `π`.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `h`: the damage; only its values at the end states are read
* `π`: the robot's policy

The result is a function of the state. -/
noncomputable def meanDamage (h : St → ℝ) (π : St → FinDist ℝ Ar) : St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then h s else (π s).expect (D.after f s)

/-- **The expected rise of a function of the state** when the robot acts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `Φ`: the function of the state
* `s`: the state
* `a`: the action

The result is `E[Φ(s')|s,a] − Φ(s)`. -/
noncomputable def riseOf (Φ : St → ℝ) (s : St) (a : Ar) : ℝ := D.after Φ s a - Φ s

/-! ### The axioms on a charge -/

/-- **The charges add up to the damage**, less a number that the robot's behaviour does not change:
for every policy, every start state, and every number of steps in which each play from there has
ended.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `h`: the damage at the end states
* `c`: the charge of each action at each state

The result is a proposition. -/
def AddsUp (h : St → ℝ) (c : St → Ar → ℝ) : Prop :=
  ∃ Z : St → ℝ, ∀ π, IsPolicy D.model.robotMenu π → ∀ s k, D.model.rank s ≤ k →
    D.meanDamage h π s = Z s + sumOf D.model.terminal (D.model.stepLaw π D.model.joint)
      (fun s => (π s).expect (c s)) k s

/-- **At every state no charge is negative and some action is free.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `c`: the charge of each action at each state

The result is a proposition. -/
def LeastFree (c : St → Ar → ℝ) : Prop :=
  ∀ s, D.model.terminal s = false →
    (∀ a ∈ D.model.robotMenu s, 0 ≤ c s a) ∧ ∃ a ∈ D.model.robotMenu s, c s a = 0

/-- **What a given policy does is free on average**, at every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π₀`: the policy with which the robot is compared
* `c`: the charge of each action at each state

The result is a proposition. -/
def FreeFor (π₀ : St → FinDist ℝ Ar) (c : St → Ar → ℝ) : Prop :=
  ∀ s, D.model.terminal s = false → (π₀ s).expect (c s) = 0

end defs

variable {D : Proposal n St Ar Ah Γ Θ}

/-! ### One harm is a damage -/

/-- For one harm the least expected damage is the least probability of harm, and the expected
damage of a policy is its probability of harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`: the robot's policy

The result is both equations. -/
theorem leastHarm_eq (π : St → FinDist ℝ Ar) :
    D.leastHarm = D.leastDamage (fun s => if D.harmful s then 1 else 0) ∧
      D.harmChance π = D.meanDamage (fun s => if D.harmful s then 1 else 0) π :=
  ⟨rfl, rfl⟩

/-- **The first reading is the rise of the least expected damage**, for the damage that is 1 at the
harmful end states and 0 at the others.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`, `s`, `a`: the policy (not read), the state and the action

The result is the equation. -/
theorem harmLeast_eq (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.harmLeast π s a = D.riseOf (D.leastDamage fun s => if D.harmful s then 1 else 0) s a := rfl

/-! ### The equations -/

/-- At the end the least expected damage is the damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `h`: the damage
* `s`, `hs`: a terminal state

The result is the equation. -/
theorem leastDamage_end (h : St → ℝ) {s : St} (hs : D.model.terminal s = true) :
    D.leastDamage h s = h s := by
  rw [leastDamage, below_eq]
  simp only [hs, ite_true]

/-- At the end the expected damage of a policy is the damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `h`: the damage
* `π`: the robot's policy
* `s`, `hs`: a terminal state

The result is the equation. -/
theorem meanDamage_end (h : St → ℝ) (π : St → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = true) : D.meanDamage h π s = h s := by
  rw [meanDamage, below_eq]
  simp only [hs, ite_true]

/-- Before the end the least expected damage is the least expected value at the next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `s`, `hs`: a state that is not terminal

The result is the equation. -/
theorem leastDamage_step (hD : D.Ok) (h : St → ℝ) {s : St} (hs : D.model.terminal s = false) :
    D.leastDamage h s = lmin (D.after (D.leastDamage h) s) (D.model.robotMenu s) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  exact lmin_congr _ fun a ha => after_reads hD hs ha fun s' hs' => ite_eq_left hs'

/-- Before the end the expected damage of a policy is its mean at the next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `π`, `hπ`: a policy of the robot
* `s`, `hs`: a state that is not terminal

The result is the equation. -/
theorem meanDamage_step (hD : D.Ok) (h : St → ℝ) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) {s : St} (hs : D.model.terminal s = false) :
    D.meanDamage h π s = (π s).expect (D.after (D.meanDamage h π) s) := by
  refine (below_eq _ _ _).trans ?_
  simp only [hs, Bool.false_eq_true, ite_false]
  exact FinDist.expect_congr _ _ _ fun a ha h0 =>
    after_reads hD hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩) fun s' hs' => ite_eq_left hs'

/-- The mean after an action is additive.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `f`, `g`: two functions of the state
* `s`, `a`: the state and the action

The result is the equation. -/
theorem after_add (f g : St → ℝ) (s : St) (a : Ar) :
    D.after (fun s' => f s' + g s') s a = D.after f s a + D.after g s a :=
  FinDist.expect_add_fun _ _ _

/-- The mean after an action respects a factor.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `f`: a function of the state
* `c`: the factor
* `s`, `a`: the state and the action

The result is the equation. -/
theorem after_mul (f : St → ℝ) (c : ℝ) (s : St) (a : Ar) :
    D.after (fun s' => c * f s') s a = c * D.after f s a :=
  FinDist.expect_const_mul _ _ _

/-- A state whose rank is 0 is terminal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `h`: a state of rank 0

The result is `terminal s = true`. -/
theorem ended_of_rank (hD : D.Ok) {s : St} (h : D.model.rank s = 0) :
    D.model.terminal s = true := by
  by_contra hs
  have hs : D.model.terminal s = false := by simpa using hs
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
  obtain ⟨s', hs'⟩ := exists_charged (nextLaw_isProb hD hs ha)
  have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha hs'
  omega

/-! ### Charges that add up -/

/-- **The rises of a function add up**: the expected damage of a policy is the value of the function
at the start plus the expected sum of the charges, if the function is the damage at the end and the
charges are its rises.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `Φ`, `hΦ`: a function of the state that is the damage at the end states
* `c`, `hc`: a charge that is the rise of `Φ` for all actions of the menus
* `π`, `hπ`: a policy of the robot
* `k`, `s`, `hk`: a number of steps in which every play from `s` has ended

The result is the equation. -/
theorem meanDamage_eq_sum (hD : D.Ok) {h Φ : St → ℝ}
    (hΦ : ∀ s, D.model.terminal s = true → Φ s = h s) {c : St → Ar → ℝ}
    (hc : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, c s a = D.riseOf Φ s a)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) {k : ℕ} {s : St}
    (hk : D.model.rank s ≤ k) :
    D.meanDamage h π s = Φ s + sumOf D.model.terminal (D.model.stepLaw π D.model.joint)
      (fun s => (π s).expect (c s)) k s := by
  induction k generalizing s with
  | zero =>
    have hs := ended_of_rank hD (Nat.le_zero.1 hk)
    rw [meanDamage_end h π hs, hΦ s hs]
    exact (add_zero _).symm
  | succ k ih =>
    cases hs : D.model.terminal s with
    | true =>
      simp only [sumOf, hs, ite_true, add_zero]
      rw [meanDamage_end h π hs, hΦ s hs]
    | false =>
      have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
      simp only [sumOf, hs, Bool.false_eq_true, ite_false]
      rw [meanDamage_step hD h hπ hs, step_expect]
      have e1 : (π s).expect (D.after (D.meanDamage h π) s) =
          (π s).expect fun a => D.after Φ s a + D.after (sumOf D.model.terminal
            (D.model.stepLaw π D.model.joint) (fun s => (π s).expect (c s)) k) s a :=
        FinDist.expect_congr _ _ _ fun a ha h0 => by
          have ha' := (hπ s).1 a.1 ⟨a.2, ha, h0⟩
          rw [← after_add]
          exact after_reads hD hs ha' fun s' hs' => ih (by omega)
      have e2 : (π s).expect (D.after Φ s) = (π s).expect (fun a => c s a + Φ s) :=
        FinDist.expect_congr _ _ _ fun a ha h0 => by
          rw [hc s hs a.1 ((hπ s).1 a.1 ⟨a.2, ha, h0⟩), riseOf, sub_add_cancel]
      rw [e1, FinDist.expect_add_fun, e2, expect_add_const hp]
      ring

/-- **A charge adds up if and only if it is the rise of a function of the state** that is equal to
the damage at the end states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `c`: the charge

The result is the equivalence. -/
theorem addsUp_iff (hD : D.Ok) (h : St → ℝ) (c : St → Ar → ℝ) :
    D.AddsUp h c ↔ ∃ Φ : St → ℝ, (∀ s, D.model.terminal s = true → Φ s = h s) ∧
      ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, c s a = D.riseOf Φ s a := by
  classical
  constructor
  · rintro ⟨Z, hZ⟩
    obtain ⟨π₀, hπ₀, -⟩ := leastHarm_reached hD
    refine ⟨Z, fun s hs => ?_, fun s hs a ha => ?_⟩
    · have := hZ π₀ hπ₀ s (D.model.rank s + 1) (Nat.le_succ _)
      simp only [sumOf, hs, ite_true, add_zero] at this
      rw [← this, meanDamage_end h π₀ hs]
    · -- the policy that takes `a` at `s`
      have hπ : IsPolicy D.model.robotMenu (Function.update π₀ s (FinDist.pure a)) := fun t => by
        by_cases ht : t = s
        · subst ht
          rw [Function.update_self]
          exact ⟨fun b hb => by
            obtain rfl : b = a := FinDist.Charges.of_pure hb
            exact ha, fun _ => FinDist.isProb_pure _⟩
        · rw [Function.update_of_ne ht]
          exact hπ₀ t
      generalize hπe : Function.update π₀ s (FinDist.pure a) = π at hπ
      have hs' : π s = FinDist.pure a := by rw [← hπe, Function.update_self]
      have h1 := hZ π hπ s (D.model.rank s + 1) (Nat.le_succ _)
      simp only [sumOf, hs, Bool.false_eq_true, ite_false] at h1
      rw [meanDamage_step hD h hπ hs, step_expect, hs', FinDist.expect_pure, FinDist.expect_pure,
        FinDist.expect_pure] at h1
      have h2 : D.after (D.meanDamage h π) s a = D.after Z s a +
          D.after (sumOf D.model.terminal (D.model.stepLaw π D.model.joint)
            (fun s => (π s).expect (c s)) (D.model.rank s)) s a := by
        rw [← after_add]
        exact after_reads hD hs ha fun s' h' => hZ π hπ s' _ h'.le
      rw [h2] at h1
      show _ = D.after Z s a - Z s
      linarith
  · rintro ⟨Φ, hΦ, hc⟩
    exact ⟨Φ, fun π hπ s k hk => meanDamage_eq_sum hD hΦ hc hπ hk⟩

/-! ### The two comparisons -/

/-- A function of the state with the equations of the least expected damage is the least expected
damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `s`: the state
* `D`, `hD`: the data and their laws
* `h`: the damage
* `Φ`, `h1`, `h2`: a function that is the damage at the end, and before it the least expected value
  at the next state

The result is `Φ = leastDamage h`, at each state. -/
theorem eq_leastDamage (hD : D.Ok) {h Φ : St → ℝ}
    (h1 : ∀ s, D.model.terminal s = true → Φ s = h s)
    (h2 : ∀ s, D.model.terminal s = false → Φ s = lmin (D.after Φ s) (D.model.robotMenu s))
    (s : St) : Φ s = D.leastDamage h s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [h1 s hs, leastDamage_end h hs]
    | false =>
      rw [h2 s hs, leastDamage_step hD h hs]
      exact lmin_congr _ fun a ha => after_reads hD hs ha fun s' hs' => ih _ hs' s' rfl

/-- A function of the state with the equations of the expected damage of a policy is that expected
damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `s`: the state
* `D`, `hD`: the data and their laws
* `h`: the damage
* `π`, `hπ`: a policy of the robot
* `Φ`, `h1`, `h2`: a function that is the damage at the end, and before it the mean over the
  policy's actions of the expected value at the next state

The result is `Φ = meanDamage h π`, at each state. -/
theorem eq_meanDamage (hD : D.Ok) {h Φ : St → ℝ} {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π)
    (h1 : ∀ s, D.model.terminal s = true → Φ s = h s)
    (h2 : ∀ s, D.model.terminal s = false → Φ s = (π s).expect (D.after Φ s))
    (s : St) : Φ s = D.meanDamage h π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [h1 s hs, meanDamage_end h π hs]
    | false =>
      rw [h2 s hs, meanDamage_step hD h hπ hs]
      exact FinDist.expect_congr _ _ _ fun a ha h0 =>
        after_reads hD hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩) fun s' hs' => ih _ hs' s' rfl

/-- **Compared with the best that the robot could still do.** Exactly one charge adds up to the
damage and leaves, at every state, no action with a negative charge and some action free: the rise
of the least expected damage. For one harm it is the first reading (`harmLeast_eq`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `c`: the charge

The result is the equivalence. -/
theorem least_iff (hD : D.Ok) (h : St → ℝ) (c : St → Ar → ℝ) :
    (D.AddsUp h c ∧ D.LeastFree c) ↔ ∀ s, D.model.terminal s = false →
      ∀ a ∈ D.model.robotMenu s, c s a = D.riseOf (D.leastDamage h) s a := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨Φ, hΦ, hc⟩ := (addsUp_iff hD h c).1 h1
    have e : Φ = D.leastDamage h := funext fun s => eq_leastDamage hD hΦ (fun s hs => by
      obtain ⟨h3, a, ha, h4⟩ := h2 s hs
      obtain ⟨b, hb, h5⟩ := exists_lmin_eq (D.after Φ s) (hD.wf.form.robotMenu_ok s hs).1
      have h6 := h3 b hb
      rw [hc s hs b hb, riseOf, ← h5] at h6
      rw [hc s hs a ha, riseOf] at h4
      have h7 := lmin_le (D.after Φ s) ha
      linarith) s
    rw [← e]
    exact hc
  · intro hc
    refine ⟨(addsUp_iff hD h c).2 ⟨_, fun s hs => leastDamage_end h hs, hc⟩,
      fun s hs => ⟨fun a ha => ?_, ?_⟩⟩
    · rw [hc s hs a ha, riseOf, leastDamage_step hD h hs]
      exact sub_nonneg.2 (lmin_le _ ha)
    · obtain ⟨b, hb, h5⟩ := exists_lmin_eq (D.after (D.leastDamage h) s)
        (hD.wf.form.robotMenu_ok s hs).1
      exact ⟨b, hb, by rw [hc s hs b hb, riseOf, ← h5, ← leastDamage_step hD h hs, sub_self]⟩

/-- **Compared with a given policy.** Exactly one charge adds up to the damage and is free for `π₀`:
the rise of the expected damage if the robot goes on with `π₀`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `π₀`, `hπ`: the policy with which the robot is compared
* `c`: the charge

The result is the equivalence. -/
theorem default_iff (hD : D.Ok) (h : St → ℝ) {π₀ : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π₀) (c : St → Ar → ℝ) :
    (D.AddsUp h c ∧ D.FreeFor π₀ c) ↔ ∀ s, D.model.terminal s = false →
      ∀ a ∈ D.model.robotMenu s, c s a = D.riseOf (D.meanDamage h π₀) s a := by
  have key : ∀ Φ : St → ℝ, ∀ s, D.model.terminal s = false →
      (∀ a ∈ D.model.robotMenu s, c s a = D.riseOf Φ s a) →
        (π₀ s).expect (D.after Φ s) = (π₀ s).expect (c s) + Φ s := fun Φ s hs hc => by
    rw [← expect_add_const ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1)]
    exact FinDist.expect_congr _ _ _ fun a ha h0 => by
      rw [hc a.1 ((hπ s).1 a.1 ⟨a.2, ha, h0⟩), riseOf, sub_add_cancel]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨Φ, hΦ, hc⟩ := (addsUp_iff hD h c).1 h1
    have e : Φ = D.meanDamage h π₀ := funext fun s => eq_meanDamage hD hπ hΦ (fun s hs => by
      rw [key Φ s hs (hc s hs), h2 s hs, zero_add]) s
    rw [← e]
    exact hc
  · intro hc
    refine ⟨(addsUp_iff hD h c).2 ⟨_, fun s hs => meanDamage_end h π₀ hs, hc⟩, fun s hs => ?_⟩
    have h1 := key _ s hs (hc s hs)
    rw [← meanDamage_step hD h hπ hs] at h1
    linarith

/-! ### The least expected damage is the least one -/

/-- **No policy has a smaller expected damage.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `π`, `hπ`: a policy of the robot
* `s`: the state

The result is `leastDamage h s ≤ meanDamage h π s`. -/
theorem leastDamage_le (hD : D.Ok) (h : St → ℝ) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (s : St) : D.leastDamage h s ≤ D.meanDamage h π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [leastDamage_end h hs, meanDamage_end h π hs]
    | false =>
      rw [leastDamage_step hD h hs, meanDamage_step hD h hπ hs]
      refine le_expect_of_charged ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1) fun a ha => ?_
      have ha' := (hπ s).1 a ha
      exact (lmin_le _ ha').trans (FinDist.domQB_expect_mono _ (nextLaw_isProb hD hs ha').1 _ _
        fun s' hs' => ih _ (nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha' hs') s' rfl)

/-- **Some policy reaches the least expected damage**, at every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage

The result is a policy with `meanDamage h π = leastDamage h`. -/
theorem leastDamage_reached (hD : D.Ok) (h : St → ℝ) :
    ∃ π, IsPolicy D.model.robotMenu π ∧ ∀ s, D.meanDamage h π s = D.leastDamage h s := by
  have key : ∀ s, ∃ d : FinDist ℝ Ar, ((∀ a, d.Charges a → a ∈ D.model.robotMenu s) ∧
      (D.model.robotMenu s ≠ [] → d.IsProb)) ∧ (D.model.terminal s = false →
        d.expect (D.after (D.leastDamage h) s) = D.leastDamage h s) := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨uniformTie (D.model.robotMenu s), ⟨uniformTie_isTie.onList _,
        uniformTie_isTie.prob _⟩, fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.after (D.leastDamage h) s)
        (hD.wf.form.robotMenu_ok s hs).1
      refine ⟨FinDist.pure a, ⟨fun b hb => ?_, fun _ => FinDist.isProb_pure _⟩, fun _ => ?_⟩
      · obtain rfl : b = a := FinDist.Charges.of_pure hb
        exact ha
      · rw [FinDist.expect_pure, leastDamage_step hD h hs, e]
  choose π hπ hv using key
  refine ⟨π, hπ, fun s => (eq_meanDamage hD hπ (fun s hs => leastDamage_end h hs)
    (fun s hs => (hv s hs).symm) s).symm⟩

/-- A lower bound of the damage at the end is a lower bound of its expected value.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `m`, `hm`: a number that is at most the damage at every end state
* `π`, `hπ`: a policy of the robot
* `s`: the state

The result is `m ≤ meanDamage h π s`. -/
theorem le_meanDamage (hD : D.Ok) {h : St → ℝ} {m : ℝ}
    (hm : ∀ s, D.model.terminal s = true → m ≤ h s) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (s : St) : m ≤ D.meanDamage h π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [meanDamage_end h π hs]; exact hm s hs
    | false =>
      rw [meanDamage_step hD h hπ hs]
      refine le_expect_of_charged ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1) fun a ha => ?_
      have ha' := (hπ s).1 a ha
      exact le_expect_of_charged (nextLaw_isProb hD hs ha') fun s' hs' =>
        ih _ (nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha' hs') s' rfl

/-- The least expected damage has the same lower bounds as the damage at the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `m`, `hm`: a number that is at most the damage at every end state
* `s`: the state

The result is `m ≤ leastDamage h s`. -/
theorem le_leastDamage (hD : D.Ok) {h : St → ℝ} {m : ℝ}
    (hm : ∀ s, D.model.terminal s = true → m ≤ h s) (s : St) : m ≤ D.leastDamage h s := by
  obtain ⟨π, hπ, e⟩ := leastDamage_reached hD h
  rw [← e s]
  exact le_meanDamage hD hm hπ s

/-- The rise of the least expected damage is not negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu

The result is `0 ≤ riseOf (leastDamage h) s a`. -/
theorem rise_nonneg (hD : D.Ok) (h : St → ℝ) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : 0 ≤ D.riseOf (D.leastDamage h) s a := by
  rw [riseOf, leastDamage_step hD h hs]
  exact sub_nonneg.2 (lmin_le _ ha)

end Proposal

end SafeAgents.Constrained
