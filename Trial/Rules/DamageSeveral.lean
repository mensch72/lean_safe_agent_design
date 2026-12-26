import Trial.Rules.Damage

/-!
# Several harms: charged one by one, or together (trial)

The robot is to avoid contributions to several harms. Each harm is a set of end states and has a
strength, a number `b_j ≥ 0`. This file compares two ways to charge the robot for an action. Let
`V_j(s)` be the least probability of harm `j` that the robot can still reach.

* **One by one** (`chargeEach`): `∑_j b_j (E[V_j(s')|s,a] − V_j(s))`, the first reading for each
  harm alone, added up.
* **Together** (`chargeAll`): `E[V(s')|s,a] − V(s)`, where `V(s)` is the least expected *total*
  damage that the robot can still reach (`leastDamage`), and the total damage at an end state is the
  sum of the strengths of the harms that have occurred (`totalDamage`).

They differ where not all harms can be avoided at once. The **conflict** of a state (`conflictOf`)
is `V(s) − ∑_j b_j V_j(s)`. It is at least 0 (`conflict_nonneg`), and it is 0 at all states if and
only if one policy reaches the least probability of every harm with a positive strength, at every
state (`conflict_iff`).

**How the two charges differ** (`each_sub_all`): the first is the second less the expected rise of
the conflict. So an action that leads into a conflict is charged less one by one, and an action that
ends a conflict is charged more. The two charges are equal at all states if and only if there is no
conflict anywhere (`each_eq_all_iff`).

**Axioms** on a way of charging, that is, a charge for each list of harms:

* `OneHarm`: one harm alone is charged by the first reading, times its strength. Both ways have it.
* `AddsUp`, for each list: the charges of a play add up to the damage, less a number that the start
  state fixes. Both ways have it (`both_addsUp`).
* `OneByOne`: the charge for two lists together is the sum of the two charges. The first way has it.
* `SomeFree`: at every state no charge is negative, and some action is free. The second way has it.
* `SameDamage`: how the damage is divided into harms does not matter. The second way has it.

Each of the last three fails for the other way, unless the robot has no influence: whatever it does,
each set of end states is reached with the same probability (`NoInfluence`).

* **`oneByOne_iff`**: `OneHarm` and `OneByOne` hold exactly for the first way.
* **`together_iff`**: `AddsUp` and `LeastFree` for each list hold exactly for the second way.
* **`same_exclusion`**, **`free_exclusion`**: `OneHarm` and `OneByOne` can hold together with
  `SameDamage`, or with `SomeFree`, if and only if the robot has no influence on the end.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Nothing is chosen.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq lmin_congr)

open scoped NNReal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### Harms and their total damage -/

/-- The number of an event at a state: 1 in the set, 0 outside.

* `St`: the states (implicit)
* `E`: the set of states
* `s`: the state

The result is a real number. -/
def inSet (E : St → Bool) (s : St) : ℝ := if E s then 1 else 0

/-- **A list of harms**: for each harm its strength, a number that is at least 0, and its set of end
states.

* `St`: the states -/
abbrev Harms (St : Type) : Type := List (ℝ≥0 × (St → Bool))

/-- **The total damage** of a list of harms: the sum of the strengths of the harms that have
occurred.

* `St`: the states (implicit)
* `l`: the harms with their strengths
* `s`: the end state

The result is a real number. -/
noncomputable def totalDamage (l : Harms St) (s : St) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * inSet x.2 s).sum

/-- A mean of sums over a list is the sum of the means.

* `α`, `d`: a distribution
* `ι`, `l`: a list
* `f`: a number for each entry of the list and each point

The result is the equation. -/
theorem expect_listSum {α ι : Type} (d : FinDist ℝ α) (l : List ι) (f : ι → α → ℝ) :
    (d.expect fun a => (l.map fun x => f x a).sum) = (l.map fun x => d.expect (f x)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simpa using FinDist.expect_const_mul d (fun _ => (1 : ℝ)) 0
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [FinDist.expect_add_fun, ih]

/-- A sum of differences over a list is the difference of the sums.

* `ι`, `l`: a list
* `f`, `g`: two numbers for each entry

The result is the equation. -/
theorem listSum_sub {ι : Type} (l : List ι) (f g : ι → ℝ) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

namespace Proposal

/-! ### The two charges, and the conflict -/

section defs

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **What the robot could still reach for each harm alone**, added up: `∑_j b_j V_j(s)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `s`: the state

The result is a real number. -/
noncomputable def eachValue (l : Harms St) (s : St) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * D.leastDamage (inSet x.2) s).sum

/-- **The harms charged one by one**: the first reading for each harm alone, times its strength,
added up.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `s`: the state
* `a`: the action

The result is a real number. -/
noncomputable def chargeEach (l : Harms St) (s : St) (a : Ar) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * D.riseOf (D.leastDamage (inSet x.2)) s a).sum

/-- **The harms charged together**: the rise of the least expected total damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `s`: the state
* `a`: the action

The result is a real number. -/
noncomputable def chargeAll (l : Harms St) (s : St) (a : Ar) : ℝ :=
  D.riseOf (D.leastDamage (totalDamage l)) s a

/-- **The conflict of a state**: by how much the least expected total damage is above what the robot
could still reach for each harm alone, added up.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `s`: the state

The result is a real number. -/
noncomputable def conflictOf (l : Harms St) (s : St) : ℝ :=
  D.leastDamage (totalDamage l) s - D.eachValue l s

/-- **The robot has no influence on the end**: each set of end states is reached with the same
probability under all policies, from every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data

The result is a proposition. -/
def NoInfluence : Prop :=
  ∀ π π', IsPolicy D.model.robotMenu π → IsPolicy D.model.robotMenu π' →
    ∀ (E : St → Bool) (s : St), D.meanDamage (inSet E) π s = D.meanDamage (inSet E) π' s

/-! ### The axioms on a way of charging -/

/-- **One harm alone is charged by the first reading**, times its strength.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `C`: the way of charging: a charge for each list of harms

The result is a proposition. -/
def OneHarm (C : Harms St → St → Ar → ℝ) : Prop :=
  ∀ (b : ℝ≥0) (E : St → Bool) (s : St), D.model.terminal s = false →
    ∀ a ∈ D.model.robotMenu s, C [(b, E)] s a = b * D.riseOf (D.leastDamage (inSet E)) s a

/-- **The charge for two lists of harms together is the sum of the two charges.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `C`: the way of charging: a charge for each list of harms

The result is a proposition. -/
def OneByOne (C : Harms St → St → Ar → ℝ) : Prop :=
  ∀ (l l' : Harms St) (s : St), D.model.terminal s = false →
    ∀ a ∈ D.model.robotMenu s, C (l ++ l') s a = C l s a + C l' s a

/-- **How the damage is divided into harms does not matter**: two lists with the same total damage
at every end state are charged alike.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `C`: the way of charging: a charge for each list of harms

The result is a proposition. -/
def SameDamage (C : Harms St → St → Ar → ℝ) : Prop :=
  ∀ l l' : Harms St, (∀ s, D.model.terminal s = true → totalDamage l s = totalDamage l' s) →
    ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, C l s a = C l' s a

/-- **For every list of harms some action is free at every state**, and no charge is negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `C`: the way of charging: a charge for each list of harms

The result is a proposition. -/
def SomeFree (C : Harms St → St → Ar → ℝ) : Prop := ∀ l : Harms St, D.LeastFree (C l)

end defs

variable {D : Proposal n St Ar Ah Γ Θ}

/-! ### Linear facts -/

/-- The mean after an action of a weighted sum over the harms.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `f`: a number for each set of end states and each state
* `s`, `a`: the state and the action

The result is the equation. -/
theorem after_list (l : Harms St) (f : (St → Bool) → St → ℝ) (s : St) (a : Ar) :
    D.after (fun s' => (l.map fun x => (x.1 : ℝ) * f x.2 s').sum) s a =
      (l.map fun x => (x.1 : ℝ) * D.after (f x.2) s a).sum :=
  (expect_listSum _ l fun x s' => (x.1 : ℝ) * f x.2 s').trans
    (congrArg List.sum (List.map_congr_left fun _ _ => FinDist.expect_const_mul _ _ _))

/-- The charge one by one is the rise of what could be reached for each harm alone.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `s`, `a`: the state and the action

The result is the equation. -/
theorem chargeEach_eq (l : Harms St) (s : St) (a : Ar) :
    D.chargeEach l s a = D.riseOf (D.eachValue l) s a := by
  have e : D.after (D.eachValue l) s a =
      (l.map fun x => (x.1 : ℝ) * D.after (D.leastDamage (inSet x.2)) s a).sum :=
    after_list l (fun E => D.leastDamage (inSet E)) s a
  rw [riseOf, e, eachValue, ← listSum_sub, chargeEach]
  exact congrArg List.sum (List.map_congr_left fun x _ => by rw [riseOf, mul_sub])

/-- At the end states what could be reached for each harm alone is the total damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `s`, `hs`: a terminal state

The result is the equation. -/
theorem eachValue_end (l : Harms St) {s : St} (hs : D.model.terminal s = true) :
    D.eachValue l s = totalDamage l s :=
  congrArg List.sum (List.map_congr_left fun x _ => by rw [leastDamage_end _ hs])

/-- The expected total damage of a policy is the sum over the harms.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths
* `π`, `hπ`: a policy of the robot
* `s`: the state

The result is `∑_j b_j P(harm j)`. -/
theorem mean_total (hD : D.Ok) (l : Harms St) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (s : St) : D.meanDamage (totalDamage l) π s =
      (l.map fun x => (x.1 : ℝ) * D.meanDamage (inSet x.2) π s).sum := by
  have h1 : ∀ s, D.model.terminal s = true →
      (l.map fun x => (x.1 : ℝ) * D.meanDamage (inSet x.2) π s).sum = totalDamage l s :=
    fun s hs => congrArg List.sum
      (List.map_congr_left fun x _ => by rw [meanDamage_end _ π hs])
  have h2 : ∀ s, D.model.terminal s = false →
      (l.map fun x => (x.1 : ℝ) * D.meanDamage (inSet x.2) π s).sum = (π s).expect
        (D.after (fun s => (l.map fun x => (x.1 : ℝ) * D.meanDamage (inSet x.2) π s).sum) s) :=
    fun s hs => by
      refine Eq.trans ?_ (congrArg (π s).expect (funext fun a =>
        after_list (D := D) l (fun E => D.meanDamage (inSet E) π) s a)).symm
      rw [expect_listSum]
      exact congrArg List.sum (List.map_congr_left fun x _ => by
        rw [FinDist.expect_const_mul, ← meanDamage_step hD _ hπ hs])
  exact (eq_meanDamage hD hπ h1 h2 s).symm

/-- Two functions of the state that agree at the end states and have the same rises are equal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `Φ`, `Φ'`: the two functions
* `h1`: they agree at the end states
* `h2`: their rises agree for all actions of the menus
* `s`: the state

The result is `Φ s = Φ' s`. -/
theorem eq_of_rise (hD : D.Ok) {Φ Φ' : St → ℝ} (h1 : ∀ s, D.model.terminal s = true → Φ s = Φ' s)
    (h2 : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      D.riseOf Φ s a = D.riseOf Φ' s a) (s : St) : Φ s = Φ' s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => exact h1 s hs
    | false =>
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
      have e1 := h2 s hs a ha
      have e2 : D.after Φ s a = D.after Φ' s a :=
        after_reads hD hs ha fun s' hs' => ih _ hs' s' rfl
      rw [riseOf, riseOf, e2] at e1
      linarith

/-! ### The conflict -/

/-- There is no conflict at the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `s`, `hs`: a terminal state

The result is `conflictOf l s = 0`. -/
theorem conflict_end (l : Harms St) {s : St} (hs : D.model.terminal s = true) :
    D.conflictOf l s = 0 := by
  rw [conflictOf, eachValue_end l hs, leastDamage_end _ hs, sub_self]

/-- What could be reached for each harm alone is at most what a policy leads to, harm by harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths
* `π`, `hπ`: a policy of the robot
* `s`: the state

The result is `∑_j b_j V_j(s) ≤ E[total damage]` for the policy. -/
theorem eachValue_le (hD : D.Ok) (l : Harms St) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (s : St) :
    D.eachValue l s ≤ D.meanDamage (totalDamage l) π s := by
  rw [mean_total hD l hπ s]
  exact List.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (leastDamage_le hD _ hπ s) x.1.2

/-- **The conflict is not negative.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths
* `s`: the state

The result is `0 ≤ conflictOf l s`. -/
theorem conflict_nonneg (hD : D.Ok) (l : Harms St) (s : St) : 0 ≤ D.conflictOf l s := by
  obtain ⟨π, hπ, h⟩ := leastDamage_reached hD (totalDamage l)
  rw [conflictOf, ← h s]
  exact sub_nonneg.2 (eachValue_le hD l hπ s)

/-- **There is no conflict if and only if one policy avoids as much of every harm as possible**: at
every state it reaches the least probability of each harm that has a positive strength.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths

The result is the equivalence. -/
theorem conflict_iff (hD : D.Ok) (l : Harms St) : (∀ s, D.conflictOf l s = 0) ↔
    ∃ π, IsPolicy D.model.robotMenu π ∧ ∀ x ∈ l, 0 < x.1 →
      ∀ s, D.meanDamage (inSet x.2) π s = D.leastDamage (inSet x.2) s := by
  constructor
  · intro h
    obtain ⟨π, hπ, hv⟩ := leastDamage_reached hD (totalDamage l)
    refine ⟨π, hπ, fun x hx h0 s => ?_⟩
    have h1 := h s
    rw [conflictOf, ← hv s, mean_total hD l hπ s, eachValue, sub_eq_zero] at h1
    have h2 : ∀ x ∈ l, (x.1 : ℝ) * D.leastDamage (inSet x.2) s ≤
        (x.1 : ℝ) * D.meanDamage (inSet x.2) π s := fun x _ =>
      mul_le_mul_of_nonneg_left (leastDamage_le hD _ hπ s) x.1.2
    have h3 : (l.map fun x => (x.1 : ℝ) * D.meanDamage (inSet x.2) π s -
        (x.1 : ℝ) * D.leastDamage (inSet x.2) s).sum = 0 := by
      rw [listSum_sub, h1, sub_self]
    have h4 := List.all_zero_of_le_zero_le_of_sum_eq_zero (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact sub_nonneg.2 (h2 x hx)) h3 (List.mem_map.2 ⟨x, hx, rfl⟩)
    exact mul_left_cancel₀ (NNReal.coe_pos.2 h0).ne' (sub_eq_zero.1 h4)
  · rintro ⟨π, hπ, h⟩ s
    refine le_antisymm ?_ (conflict_nonneg hD l s)
    refine sub_nonpos.2 ((leastDamage_le hD _ hπ s).trans (le_of_eq ?_))
    rw [mean_total hD l hπ s, eachValue]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x.1) with h0 | h0
    · rw [← h0, NNReal.coe_zero, zero_mul, zero_mul]
    · rw [h x hx h0 s]

/-- **How the two charges differ**: one by one, the charge is the one for all harms together less
the expected rise of the conflict.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `s`, `a`: the state and the action

The result is the equation. -/
theorem each_sub_all (l : Harms St) (s : St) (a : Ar) :
    D.chargeEach l s a = D.chargeAll l s a - D.riseOf (D.conflictOf l) s a := by
  have e : D.after (D.leastDamage (totalDamage l)) s a =
      D.after (D.conflictOf l) s a + D.after (D.eachValue l) s a := by
    rw [← after_add]
    exact congrArg (fun f => D.after f s a) (funext fun s' => (sub_add_cancel _ _).symm)
  rw [chargeEach_eq, chargeAll, riseOf, riseOf, riseOf, e, conflictOf]
  ring

/-- **The two charges are equal if and only if there is no conflict.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths

The result is the equivalence. -/
theorem each_eq_all_iff (hD : D.Ok) (l : Harms St) :
    (∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      D.chargeEach l s a = D.chargeAll l s a) ↔ ∀ s, D.conflictOf l s = 0 := by
  constructor
  · intro h s
    refine sub_eq_zero.2 (eq_of_rise hD (fun s hs => ?_) (fun s hs a ha => ?_) s)
    · rw [eachValue_end l hs, leastDamage_end _ hs]
    · rw [← chargeEach_eq]
      exact (h s hs a ha).symm
  · intro h s _ a _
    have e : D.eachValue l = D.leastDamage (totalDamage l) :=
      funext fun s => (sub_eq_zero.1 (h s)).symm
    rw [chargeEach_eq, e, chargeAll]

/-- **Both charges add up to the total damage**, less a number that the start state fixes.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths

The result is this for both. -/
theorem both_addsUp (hD : D.Ok) (l : Harms St) :
    D.AddsUp (totalDamage l) (D.chargeEach l) ∧ D.AddsUp (totalDamage l) (D.chargeAll l) :=
  ⟨(addsUp_iff hD _ _).2 ⟨D.eachValue l, fun _ hs => eachValue_end l hs,
    fun s _ a _ => chargeEach_eq l s a⟩,
   (addsUp_iff hD _ _).2 ⟨_, fun _ hs => leastDamage_end _ hs, fun _ _ _ _ => rfl⟩⟩

/-- **One by one, some action is free at every state if and only if there is no conflict.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths

The result is the equivalence. -/
theorem each_free_iff (hD : D.Ok) (l : Harms St) :
    D.LeastFree (D.chargeEach l) ↔ ∀ s, D.conflictOf l s = 0 := by
  rw [← each_eq_all_iff hD l]
  exact ⟨fun h => (least_iff hD _ _).1 ⟨(both_addsUp hD l).1, h⟩,
    fun h => ((least_iff hD (totalDamage l) _).2 h).2⟩

/-! ### The two ways, by axioms -/

/-- **One by one**: a way of charging has `OneHarm` and `OneByOne` if and only if it is the first
reading for each harm alone, times its strength, added up.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `C`: the way of charging

The result is the equivalence. -/
theorem oneByOne_iff (C : Harms St → St → Ar → ℝ) : (D.OneHarm C ∧ D.OneByOne C) ↔
    ∀ l s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      C l s a = D.chargeEach l s a := by
  constructor
  · rintro ⟨h1, h2⟩ l s hs a ha
    induction l with
    | nil =>
      have := h2 [] [] s hs a ha
      rw [List.append_nil] at this
      show C [] s a = 0
      linarith
    | cons x l ih =>
      have := h2 [x] l s hs a ha
      rw [List.singleton_append] at this
      rw [this, ih, h1 x.1 x.2 s hs a ha]
      simp only [chargeEach, List.map_cons, List.sum_cons]
  · intro h
    refine ⟨fun b E s hs a ha => ?_, fun l l' s hs a ha => ?_⟩
    · rw [h _ s hs a ha]
      simp only [chargeEach, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    · rw [h _ s hs a ha, h _ s hs a ha, h _ s hs a ha]
      simp only [chargeEach, List.map_append, List.sum_append]

/-- **Together**: the charges for each list add up to its total damage and leave some action free at
every state if and only if they are the rises of the least expected total damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `C`: the way of charging

The result is the equivalence. -/
theorem together_iff (hD : D.Ok) (C : Harms St → St → Ar → ℝ) :
    ((∀ l, D.AddsUp (totalDamage l) (C l)) ∧ D.SomeFree C) ↔
      ∀ l s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
        C l s a = D.chargeAll l s a :=
  ⟨fun h l => (least_iff hD _ _).1 ⟨h.1 l, h.2 l⟩,
    fun h => ⟨fun l => ((least_iff hD _ _).2 (h l)).1, fun l => ((least_iff hD _ _).2 (h l)).2⟩⟩

/-- The least expected damage reads the damage at the end states only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`, `h'`, `e`: two damages that agree at the end states
* `s`: the state

The result is the equation. -/
theorem leastDamage_congr (hD : D.Ok) {h h' : St → ℝ}
    (e : ∀ s, D.model.terminal s = true → h s = h' s) (s : St) :
    D.leastDamage h s = D.leastDamage h' s :=
  eq_leastDamage hD (fun s hs => by rw [leastDamage_end h hs, e s hs])
    (fun _ hs => leastDamage_step hD h hs) s

/-- The least expected damage for a factor times the damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the damage
* `b`: the factor, at least 0
* `s`: the state

The result is the equation. -/
theorem leastDamage_mul (hD : D.Ok) (h : St → ℝ) (b : ℝ≥0) (s : St) :
    D.leastDamage (fun s => (b : ℝ) * h s) s = b * D.leastDamage h s := by
  refine (eq_leastDamage hD (Φ := fun s => (b : ℝ) * D.leastDamage h s)
    (fun s hs => by rw [leastDamage_end h hs]) (fun s hs => ?_) s).symm
  obtain ⟨a, ha, e1⟩ := exists_lmin_eq (D.after (D.leastDamage h) s)
    (hD.wf.form.robotMenu_ok s hs).1
  obtain ⟨c, hc, e2⟩ := exists_lmin_eq (D.after (fun s => (b : ℝ) * D.leastDamage h s) s)
    (hD.wf.form.robotMenu_ok s hs).1
  have h1 := lmin_le (D.after (D.leastDamage h) s) hc
  have h2 := lmin_le (D.after (fun s => (b : ℝ) * D.leastDamage h s) s) ha
  rw [after_mul, ← e1, ← leastDamage_step hD h hs] at h2
  rw [← leastDamage_step hD h hs] at h1
  refine le_antisymm ?_ h2
  rw [e2, after_mul]
  exact mul_le_mul_of_nonneg_left h1 b.2

/-- **Together: one harm alone is charged by the first reading, and the division into harms does not
matter.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws

The result is both axioms for `chargeAll`. -/
theorem all_facts (hD : D.Ok) : D.OneHarm D.chargeAll ∧ D.SameDamage D.chargeAll := by
  refine ⟨fun b E s _ a _ => ?_, fun l l' h s _ a _ => ?_⟩
  · have e : D.leastDamage (totalDamage [(b, E)]) =
        fun s => (b : ℝ) * D.leastDamage (inSet E) s := funext fun s => by
      rw [← leastDamage_mul hD]
      exact congrArg (fun h => D.leastDamage h s) (funext fun s => by
        simp only [totalDamage, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero])
    rw [chargeAll, e, riseOf, after_mul, riseOf]
    ring
  · have e : D.leastDamage (totalDamage l) = D.leastDamage (totalDamage l') :=
      funext (leastDamage_congr hD h)
    rw [chargeAll, e, chargeAll]

/-! ### What excludes what -/

/-- Without influence the least probability of a set is the probability under every policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the robot has no influence on the end
* `π`, `hπ`: a policy of the robot
* `E`: a set of end states
* `s`: the state

The result is the equation. -/
theorem least_of_noInfluence (hD : D.Ok) (h : D.NoInfluence) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (E : St → Bool) (s : St) :
    D.meanDamage (inSet E) π s = D.leastDamage (inSet E) s := by
  obtain ⟨π', hπ', e⟩ := leastDamage_reached hD (inSet E)
  rw [← e s]
  exact h π π' hπ hπ' E s

/-- Without influence there is no conflict, for any list of harms.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `h`: the robot has no influence on the end
* `l`: the harms with their strengths
* `s`: the state

The result is `conflictOf l s = 0`. -/
theorem conflict_of_noInfluence (hD : D.Ok) (h : D.NoInfluence) (l : Harms St) (s : St) :
    D.conflictOf l s = 0 := by
  obtain ⟨π, hπ, -⟩ := leastDamage_reached hD (totalDamage l)
  exact (conflict_iff hD l).2
    ⟨π, hπ, fun x _ _ s => least_of_noInfluence hD h hπ x.2 s⟩ s

/-- **One by one, and the division into harms does not matter: only without influence.** Some way of
charging has `OneHarm`, `OneByOne` and `SameDamage` if and only if the robot has no influence on the
end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws

The result is the equivalence. -/
theorem same_exclusion (hD : D.Ok) :
    (∃ C, D.OneHarm C ∧ D.OneByOne C ∧ D.SameDamage C) ↔ D.NoInfluence := by
  constructor
  · rintro ⟨C, h1, h2, h3⟩
    have hC := (oneByOne_iff C).1 ⟨h1, h2⟩
    -- the least probabilities of a set and of its complement add up to 1
    have key : ∀ (E : St → Bool) (s : St),
        D.leastDamage (inSet E) s + D.leastDamage (inSet fun s => !E s) s = 1 := by
      intro E s
      have e0 : D.eachValue [(1, E), (1, fun s => !E s)] s =
          D.eachValue [(1, fun _ => true)] s := by
        refine eq_of_rise hD (fun s hs => ?_) (fun s hs a ha => ?_) s
        · rw [eachValue_end _ hs, eachValue_end _ hs]
          cases h : E s <;> simp [totalDamage, inSet, h]
        · rw [← chargeEach_eq, ← chargeEach_eq, ← hC _ s hs a ha, ← hC _ s hs a ha]
          exact h3 _ _ (fun s _ => by cases h : E s <;> simp [totalDamage, inSet, h]) s hs a ha
      have e1 : D.leastDamage (inSet fun _ : St => true) s = 1 := by
        obtain ⟨π, hπ, e⟩ := leastDamage_reached hD (inSet fun _ : St => true)
        rw [← e s]
        refine (eq_meanDamage hD hπ (Φ := fun _ => 1) (fun s _ => by simp [inSet])
          (fun s hs => ?_) s).symm
        have h4 : (π s).expect (D.after (fun _ => (1 : ℝ)) s) = (π s).expect fun _ => (1 : ℝ) :=
          FinDist.expect_congr _ _ _ fun a ha h0 => by
            have := (nextLaw_isProb hD hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩)).2
            rwa [FinDist.mass_eq_expect] at this
        rw [h4, ← FinDist.mass_eq_expect]
        exact ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).2.symm
      simpa [eachValue, e1] using e0
    -- so every policy has the least probability of every set
    have all : ∀ π, IsPolicy D.model.robotMenu π → ∀ (E : St → Bool) (s : St),
        D.meanDamage (inSet E) π s = D.leastDamage (inSet E) s := by
      intro π hπ E s
      have h4 := eachValue_le hD [(1, E), (1, fun s => !E s)] hπ s
      have h5 := leastDamage_le hD (inSet E) hπ s
      have h6 := leastDamage_le hD (inSet fun s => !E s) hπ s
      have h7 : D.meanDamage (inSet E) π s + D.meanDamage (inSet fun s => !E s) π s = 1 := by
        have h8 := mean_total hD [(1, E), (1, fun s => !E s)] hπ s
        have h9 : D.meanDamage (totalDamage [(1, E), (1, fun s => !E s)]) π s = 1 := by
          refine (eq_meanDamage hD hπ (Φ := fun _ => 1) (fun s _ => ?_) (fun s hs => ?_) s).symm
          · cases h : E s <;> simp [totalDamage, inSet, h]
          · have h4 : (π s).expect (D.after (fun _ => (1 : ℝ)) s) =
                (π s).expect fun _ => (1 : ℝ) :=
              FinDist.expect_congr _ _ _ fun a ha h0 => by
                have := (nextLaw_isProb hD hs ((hπ s).1 a.1 ⟨a.2, ha, h0⟩)).2
                rwa [FinDist.mass_eq_expect] at this
            rw [h4, ← FinDist.mass_eq_expect]
            exact ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).2.symm
        rw [h9] at h8
        simpa using h8.symm
      have h10 := key E s
      linarith
    exact fun π π' hπ hπ' E s => (all π hπ E s).trans (all π' hπ' E s).symm
  · intro h
    refine ⟨D.chargeEach, ((oneByOne_iff _).2 fun _ _ _ _ _ => rfl).1,
      ((oneByOne_iff _).2 fun _ _ _ _ _ => rfl).2, fun l l' e s hs a ha => ?_⟩
    rw [(each_eq_all_iff hD l).2 (conflict_of_noInfluence hD h l) s hs a ha,
      (each_eq_all_iff hD l').2 (conflict_of_noInfluence hD h l') s hs a ha]
    exact (all_facts hD).2 l l' e s hs a ha

/-- **One by one, and some action is free at every state: only without influence.** Some way of
charging has `OneHarm`, `OneByOne` and `SomeFree` if and only if the robot has no influence on the
end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws

The result is the equivalence. -/
theorem free_exclusion (hD : D.Ok) :
    (∃ C, D.OneHarm C ∧ D.OneByOne C ∧ D.SomeFree C) ↔ D.NoInfluence := by
  constructor
  · rintro ⟨C, h1, h2, h3⟩
    have hC := (oneByOne_iff C).1 ⟨h1, h2⟩
    refine (same_exclusion hD).1 ⟨C, h1, h2, fun l l' e s hs a ha => ?_⟩
    have all : ∀ l, ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
        C l s a = D.chargeAll l s a := fun l =>
      (least_iff hD (totalDamage l) (C l)).1 ⟨(addsUp_iff hD _ _).2 ⟨D.eachValue l,
        fun _ hs => eachValue_end l hs, fun s hs a ha =>
          (hC l s hs a ha).trans (chargeEach_eq l s a)⟩, h3 l⟩
    rw [all l s hs a ha, all l' s hs a ha]
    exact (all_facts hD).2 l l' e s hs a ha
  · intro h
    exact ⟨D.chargeEach, ((oneByOne_iff _).2 fun _ _ _ _ _ => rfl).1,
      ((oneByOne_iff _).2 fun _ _ _ _ _ => rfl).2,
      fun l => (each_free_iff hD l).2 (conflict_of_noInfluence hD h l)⟩

end Proposal

end SafeAgents.Constrained
