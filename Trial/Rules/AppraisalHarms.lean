import Trial.Rules.AppraisalPeople

/-!
# Several harms, for every way to rate what comes next

`DamageSeveral.lean` puts several harms together for the mean over what the robot predicts. This
file does it for every appraisal (`Appraisal.lean`), so also for the worst that the humans may do. A
harm is a set of end states with a strength. The *total damage* of a play is the sum of the
strengths of the harms that have occurred.

**Ways to charge the robot for an action:**

* **one by one** (`each`): for each harm by how much the action raises its least rating, times its
  strength, all added up;
* **together** (`all`): by how much the action raises the least rating of the total damage;
* **both** (`both`): the sum of the two.

All three are cases of `charge`, which takes a list of damages with strengths and adds up the rises.

**Axioms** for a way of charging, that is, a charge for each list of harms:

* `OneHarm`: one harm alone is charged by the rise of its least rating, times its strength.
* `Proposal.OneByOne`: the charge for two lists together is the sum of the two charges.
* `AddsUp` for each list: the rating of the total damage less all charges is the same for every
  policy.
* `Proposal.SomeFree`: no charge is negative, and at every state some action is free.
* `Proposal.SameDamage`: how the damage is divided into harms does not matter.
* `NewHarm`: an action that raises the least rating of a harm with a positive strength is charged.

**What is proved.**

* `oneByOne_iff`: `OneHarm` and `OneByOne` hold exactly for the first way. `together_iff`: `AddsUp`
  and `SomeFree` hold exactly for the second way. `all_facts`, `each_newHarm`, `both_newHarm`:
  further axioms that hold.
* `newHarm_free_iff`: `NewHarm` and `SomeFree` can hold together if and only if at every state one
  and the same action is best against every harm. `each_someFree_iff`: under the same condition the
  charge one by one leaves some action free for every list.
* `least_total_le`, `le_least_total`: how the least rating of the total damage compares with the sum
  of the least ratings. For the mean and for the best case it is at least the sum. For the worst
  case it is at most the sum, if one policy of the robot is best against each of the harms. In
  general it can be smaller or greater (`AppraisalExample.lean`, `DamageExample.lean`).
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq le_lmin lmin_congr lmax lmax_le le_lmax
  exists_lmax_eq)
open scoped NNReal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- A list of damages, each with a strength. A damage is a number for each end state.

* `St`: the states

The result is a type. -/
abbrev Damages (St : Type) : Type := List (ℝ≥0 × (St → ℝ))

/-- Harms as damages: the damage is 1 at the states of the harm and 0 elsewhere.

* `St`: the states (implicit)
* `l`: the harms with their strengths

The result is a list of damages. -/
def asDamages (l : Harms St) : Damages St := l.map fun x => (x.1, inSet x.2)

namespace Appraisal

variable {D : Proposal n St Ar Ah Γ Θ}

section defs

variable (O : Appraisal D)

/-- **The charge for a list of damages**: for each of them by how much the action raises its least
rating, times its strength, all added up.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `l`: the damages with their strengths
* `s`: the state
* `a`: the action of the robot

The result is a real number. -/
noncomputable def charge (l : Damages St) (s : St) (a : Ar) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * O.rise (O.least x.2) s a).sum

/-- **One by one**: each harm is charged alone.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `l`: the harms with their strengths

The result is a charge for each state and action. -/
noncomputable def each (l : Harms St) : St → Ar → ℝ := O.charge (asDamages l)

/-- **Together**: only the total damage is charged.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `l`: the harms with their strengths

The result is a charge for each state and action. -/
noncomputable def all (l : Harms St) : St → Ar → ℝ := O.charge [(1, totalDamage l)]

/-- **Both**: the total damage and each harm alone are charged.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `l`: the harms with their strengths

The result is a charge for each state and action. -/
noncomputable def both (l : Harms St) : St → Ar → ℝ :=
  O.charge ((1, totalDamage l) :: asDamages l)

/-- The least ratings of the harms, each times its strength, added up.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `l`: the harms with their strengths
* `s`: the state

The result is a real number. -/
noncomputable def eachLeast (l : Harms St) (s : St) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * O.least (inSet x.2) s).sum

/-- **One harm alone is charged by the rise of its least rating**, times its strength.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `C`: the way of charging: a charge for each list of harms

The result is a proposition. -/
def OneHarm (C : Harms St → St → Ar → ℝ) : Prop :=
  ∀ (b : ℝ≥0) (E : St → Bool) (s : St), D.model.terminal s = false →
    ∀ a ∈ D.model.robotMenu s, C [(b, E)] s a = b * O.rise (O.least (inSet E)) s a

/-- **What makes a harm more possible is charged**: if an action raises the least rating of some
harm of the list with a positive strength, its charge is positive.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `C`: the way of charging: a charge for each list of harms

The result is a proposition. -/
def NewHarm (C : Harms St → St → Ar → ℝ) : Prop :=
  ∀ (l : Harms St) (s : St), D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
    (∃ x ∈ l, 0 < x.1 ∧ 0 < O.rise (O.least (inSet x.2)) s a) → 0 < C l s a

/-- A factor can be taken out of a rating.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal

The result is a proposition. -/
def Scales : Prop :=
  ∀ (b : ℝ≥0) (f : St → ℝ) (s : St), D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
    O.rate s a (fun s' => (b : ℝ) * f s') = b * O.rate s a f

/-- The rating of a sum is at most the sum of the ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal

The result is a proposition. -/
def SubAdds : Prop :=
  ∀ (f g : St → ℝ) (s : St), D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
    O.rate s a (fun s' => f s' + g s') ≤ O.rate s a f + O.rate s a g

/-- The rating of a sum is at least the sum of the ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal

The result is a proposition. -/
def SuperAdds : Prop :=
  ∀ (f g : St → ℝ) (s : St), D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
    O.rate s a f + O.rate s a g ≤ O.rate s a (fun s' => f s' + g s')

end defs

variable {O : Appraisal D}

/-- The charge one by one, written out.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `l`: the harms with their strengths
* `s`: the state
* `a`: the action of the robot

The result is an equation. -/
theorem each_eq (l : Harms St) (s : St) (a : Ar) :
    O.each l s a = (l.map fun x => (x.1 : ℝ) * O.rise (O.least (inSet x.2)) s a).sum := by
  rw [each, charge, asDamages, List.map_map]
  rfl

/-- The charge together, written out.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `l`: the harms with their strengths
* `s`: the state
* `a`: the action of the robot

The result is an equation. -/
theorem all_eq (l : Harms St) (s : St) (a : Ar) :
    O.all l s a = O.rise (O.least (totalDamage l)) s a := by
  simp [all, charge]

/-- The third way is the sum of the first two.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `l`: the harms with their strengths
* `s`: the state
* `a`: the action of the robot

The result is an equation. -/
theorem both_eq (l : Harms St) (s : St) (a : Ar) :
    O.both l s a = O.all l s a + O.each l s a := by
  rw [all_eq, both, each, charge, charge, List.map_cons, List.sum_cons, NNReal.coe_one, one_mul]

/-- No charge is negative, and it is at least the part of each damage.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `l`: the damages with their strengths
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `ha`: the action is on the menu

The result is the two statements. -/
theorem charge_ge (l : Damages St) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : 0 ≤ O.charge l s a ∧
      ∀ x ∈ l, (x.1 : ℝ) * O.rise (O.least x.2) s a ≤ O.charge l s a := by
  have h0 : ∀ y ∈ l.map fun x => (x.1 : ℝ) * O.rise (O.least x.2) s a, 0 ≤ y := fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg x.1.2 (rise_nonneg _ hs ha)
  exact ⟨List.sum_nonneg h0, fun x hx => List.single_le_sum h0 _ (List.mem_map.2 ⟨x, hx, rfl⟩)⟩

/-- **What singles out the charge one by one**: `OneHarm` and `OneByOne`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `C`: the way of charging: a charge for each list of harms

The result is the equivalence. -/
theorem oneByOne_iff (C : Harms St → St → Ar → ℝ) : (O.OneHarm C ∧ D.OneByOne C) ↔
    ∀ l s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, C l s a = O.each l s a := by
  constructor
  · rintro ⟨h1, h2⟩ l s hs a ha
    rw [each_eq]
    induction l with
    | nil =>
      have := h2 [] [] s hs a ha
      rw [List.append_nil] at this
      show C [] s a = 0
      linarith
    | cons x l ih =>
      have := h2 [x] l s hs a ha
      rw [List.singleton_append] at this
      rw [this, ih, h1 x.1 x.2 s hs a ha, List.map_cons, List.sum_cons]
  · intro h
    refine ⟨fun b E s hs a ha => ?_, fun l l' s hs a ha => ?_⟩
    · rw [h _ s hs a ha, each_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    · rw [h _ s hs a ha, h _ s hs a ha, h _ s hs a ha, each_eq, each_eq, each_eq,
        List.map_append, List.sum_append]

/-- **What singles out the charge together**: for each list the charges add up to its total damage,
none is negative, and at every state some action is free.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `C`: the way of charging: a charge for each list of harms

The result is the equivalence. -/
theorem together_iff (hD : D.Ok) (C : Harms St → St → Ar → ℝ) :
    ((∀ l, O.AddsUp (totalDamage l) (C l)) ∧ D.SomeFree C) ↔
      ∀ l s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, C l s a = O.all l s a := by
  simp only [all_eq]
  exact ⟨fun h l => (least_iff hD _ _).1 ⟨h.1 l, h.2 l⟩,
    fun h => ⟨fun l => ((least_iff hD _ _).2 (h l)).1, fun l => ((least_iff hD _ _).2 (h l)).2⟩⟩

/-- The least rating depends only on the damage at the end states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: a damage (implicit)
* `h'`: another damage (implicit)
* `e`: the two are equal at the end states
* `s`: the state

The result is an equation. -/
theorem least_congr {h h' : St → ℝ} (e : ∀ s, D.model.terminal s = true → h s = h' s) (s : St) :
    O.least h s = O.least h' s :=
  eq_least (fun s hs => by rw [least_end h hs, e s hs]) (fun _ hs => least_step h hs) s

/-- A factor can be taken out of the least rating.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `hS`: factors can be taken out of a rating
* `h`: the damage of each end state
* `b`: the factor
* `s`: the state

The result is an equation. -/
theorem least_scale (hD : D.Ok) (hS : O.Scales) (h : St → ℝ) (b : ℝ≥0) (s : St) :
    O.least (fun s => (b : ℝ) * h s) s = b * O.least h s := by
  refine (eq_least (Φ := fun s => (b : ℝ) * O.least h s)
    (fun s hs => by rw [least_end h hs]) (fun s hs => ?_) s).symm
  have hm := (hD.wf.form.robotMenu_ok s hs).1
  obtain ⟨a, ha, e1⟩ := exists_lmin_eq (fun a => O.rate s a (O.least h)) hm
  refine le_antisymm (le_lmin _ hm fun a ha => ?_) ?_
  · rw [hS b _ s hs a ha, least_step h hs]
    exact mul_le_mul_of_nonneg_left (lmin_le (fun a => O.rate s a (O.least h)) ha) b.2
  · refine (lmin_le (fun a => O.rate s a fun s => (b : ℝ) * O.least h s) ha).trans (le_of_eq ?_)
    rw [hS b _ s hs a ha, least_step h hs, e1]

/-- Further axioms that the charge together has: one harm alone is charged as in the first way, and
how the damage is divided into harms does not matter.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `hS`: factors can be taken out of a rating

The result is the two statements. -/
theorem all_facts (hD : D.Ok) (hS : O.Scales) : O.OneHarm O.all ∧ D.SameDamage O.all := by
  refine ⟨fun b E s hs a ha => ?_, fun l l' h s _ a _ => ?_⟩
  · have e : O.least (totalDamage [(b, E)]) = fun s => (b : ℝ) * O.least (inSet E) s :=
      funext fun s => by
        rw [← least_scale hD hS]
        exact congrArg (fun h => O.least h s) (funext fun s => by
          simp only [totalDamage, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero])
    rw [all_eq, e, rise, hS b _ s hs a ha, rise]
    ring
  · rw [all_eq, all_eq, funext (least_congr (O := O) h)]

/-- The charge one by one has `NewHarm`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)

The result is this statement. -/
theorem each_newHarm : O.NewHarm O.each := by
  rintro l s hs a ha ⟨x, hx, h0, h1⟩
  exact (mul_pos (NNReal.coe_pos.2 h0) h1).trans_le
    ((charge_ge (asDamages l) hs ha).2 (x.1, inSet x.2) (List.mem_map.2 ⟨x, hx, rfl⟩))

/-- The third way has `NewHarm`, too.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)

The result is this statement. -/
theorem both_newHarm : O.NewHarm O.both := by
  rintro l s hs a ha ⟨x, hx, h0, h1⟩
  exact (mul_pos (NNReal.coe_pos.2 h0) h1).trans_le ((charge_ge ((1, totalDamage l) ::
    asDamages l) hs ha).2 (x.1, inSet x.2) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩)))

/-- If at every state one action is best against every harm, the charge one by one leaves it free
for every list.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `h`: at every state before the end one action is best against every harm

The result is `SomeFree`. -/
theorem each_someFree (h : ∀ s, D.model.terminal s = false → ∃ a ∈ D.model.robotMenu s,
    ∀ E : St → Bool, O.rise (O.least (inSet E)) s a = 0) : D.SomeFree O.each := fun l s hs => by
  refine ⟨fun a ha => (charge_ge _ hs ha).1, ?_⟩
  obtain ⟨a, ha, h0⟩ := h s hs
  refine ⟨a, ha, ?_⟩
  rw [each_eq]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  rw [h0 x.2, mul_zero]

/-- **When a charge for every new harm leaves some action free**: if and only if at every state
there is one action that is best against every harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)

The result is the equivalence. -/
theorem newHarm_free_iff : (∃ C, O.NewHarm C ∧ D.SomeFree C) ↔
    ∀ s, D.model.terminal s = false → ∃ a ∈ D.model.robotMenu s,
      ∀ E : St → Bool, O.rise (O.least (inSet E)) s a = 0 := by
  constructor
  · rintro ⟨C, h1, h2⟩ s hs
    by_contra h
    push Not at h
    have h' : ∀ a, ∃ E : St → Bool, a ∈ D.model.robotMenu s →
        0 < O.rise (O.least (inSet E)) s a := fun a => by
      by_cases ha : a ∈ D.model.robotMenu s
      · obtain ⟨E, hE⟩ := h a ha
        exact ⟨E, fun _ => lt_of_le_of_ne (rise_nonneg _ hs ha) hE.symm⟩
      · exact ⟨fun _ => true, fun h => absurd h ha⟩
    choose E hE using h'
    obtain ⟨a, ha, h0⟩ := (h2 ((D.model.robotMenu s).map fun a => (1, E a)) s hs).2
    exact (h1 _ s hs a ha ⟨(1, E a), List.mem_map.2 ⟨a, ha, rfl⟩, zero_lt_one, hE a ha⟩).ne' h0
  · exact fun h => ⟨O.each, each_newHarm, each_someFree h⟩

/-- **When the charge one by one leaves some action free**, for every list of harms: if and only if
at every state there is one action that is best against every harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)

The result is the equivalence. -/
theorem each_someFree_iff : D.SomeFree O.each ↔
    ∀ s, D.model.terminal s = false → ∃ a ∈ D.model.robotMenu s,
      ∀ E : St → Bool, O.rise (O.least (inSet E)) s a = 0 :=
  ⟨fun h => newHarm_free_iff.1 ⟨_, each_newHarm, h⟩, each_someFree⟩

/-- The rating of a weighted sum is at most the sum of the ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hS`: factors can be taken out of a rating
* `hA`: the rating of a sum is at most the sum of the ratings
* `l`: the harms with their strengths
* `f`: a number for each harm and each state
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `ha`: the action is on the menu

The result is the inequality. -/
theorem rate_sum_le (hS : O.Scales) (hA : O.SubAdds) (l : Harms St) (f : (St → Bool) → St → ℝ)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    O.rate s a (fun s' => (l.map fun x => (x.1 : ℝ) * f x.2 s').sum) ≤
      (l.map fun x => (x.1 : ℝ) * O.rate s a (f x.2)).sum := by
  induction l with
  | nil =>
    have := hS 0 (fun _ => 0) s hs a ha
    simpa using this.le
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (hA _ _ s hs a ha).trans (add_le_add (hS x.1 _ s hs a ha).le ih)

/-- The rating of a weighted sum is at least the sum of the ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hS`: factors can be taken out of a rating
* `hA`: the rating of a sum is at least the sum of the ratings
* `l`: the harms with their strengths
* `f`: a number for each harm and each state
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `ha`: the action is on the menu

The result is the inequality. -/
theorem le_rate_sum (hS : O.Scales) (hA : O.SuperAdds) (l : Harms St)
    (f : (St → Bool) → St → ℝ) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : (l.map fun x => (x.1 : ℝ) * O.rate s a (f x.2)).sum ≤
      O.rate s a fun s' => (l.map fun x => (x.1 : ℝ) * f x.2 s').sum := by
  induction l with
  | nil =>
    have := hS 0 (fun _ => 0) s hs a ha
    simpa using this.ge
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (add_le_add (hS x.1 _ s hs a ha).ge ih).trans (hA _ _ s hs a ha)

/-- For one policy: the rating of the total damage is at most the sum of the ratings of the harms.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `hS`: factors can be taken out of a rating
* `hA`: the rating of a sum is at most the sum of the ratings
* `l`: the harms with their strengths
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `s`: the state

The result is the inequality. -/
theorem run_total_le (hD : D.Ok) (hS : O.Scales) (hA : O.SubAdds) (l : Harms St)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (s : St) :
    O.run (totalDamage l) (fun _ _ => 0) π s ≤
      (l.map fun x => (x.1 : ℝ) * O.run (inSet x.2) (fun _ _ => 0) π s).sum := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [run_end _ _ π hs]
      exact le_of_eq (congrArg List.sum (List.map_congr_left fun x _ => by
        rw [run_end _ _ π hs]))
    | false =>
      have e : (l.map fun x => (x.1 : ℝ) * O.run (inSet x.2) (fun _ _ => 0) π s) =
          l.map fun x => (π s).expect fun a =>
            (x.1 : ℝ) * O.rate s a (O.run (inSet x.2) (fun _ _ => 0) π) :=
        List.map_congr_left fun x _ => by
          rw [run_step _ _ hπ hs, ← FinDist.expect_const_mul]
          simp only [sub_zero]
      rw [e, run_step _ _ hπ hs, ← expect_listSum]
      refine FinDist.domQB_expect_mono _ ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).1 _ _
        fun a ha' => ?_
      have ha := (hπ s).1 a ha'
      rw [sub_zero]
      exact (O.mono hs ha fun s' hs' => ih _ hs' s' rfl).trans
        (rate_sum_le hS hA l (fun E => O.run (inSet E) (fun _ _ => 0) π) hs ha)

/-- For one policy: the rating of the total damage is at least the sum of the ratings of the harms.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `hS`: factors can be taken out of a rating
* `hA`: the rating of a sum is at least the sum of the ratings
* `l`: the harms with their strengths
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `s`: the state

The result is the inequality. -/
theorem le_run_total (hD : D.Ok) (hS : O.Scales) (hA : O.SuperAdds) (l : Harms St)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (s : St) :
    (l.map fun x => (x.1 : ℝ) * O.run (inSet x.2) (fun _ _ => 0) π s).sum ≤
      O.run (totalDamage l) (fun _ _ => 0) π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [run_end _ _ π hs]
      exact le_of_eq (congrArg List.sum (List.map_congr_left fun x _ => by
        rw [run_end _ _ π hs]))
    | false =>
      have e : (l.map fun x => (x.1 : ℝ) * O.run (inSet x.2) (fun _ _ => 0) π s) =
          l.map fun x => (π s).expect fun a =>
            (x.1 : ℝ) * O.rate s a (O.run (inSet x.2) (fun _ _ => 0) π) :=
        List.map_congr_left fun x _ => by
          rw [run_step _ _ hπ hs, ← FinDist.expect_const_mul]
          simp only [sub_zero]
      rw [e, run_step _ _ hπ hs, ← expect_listSum]
      refine FinDist.domQB_expect_mono _ ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).1 _ _
        fun a ha' => ?_
      have ha := (hπ s).1 a ha'
      rw [sub_zero]
      exact (le_rate_sum hS hA l (fun E => O.run (inSet E) (fun _ _ => 0) π) hs ha).trans
        (O.mono hs ha fun s' hs' => ih _ hs' s' rfl)

/-- **If one policy is best against each harm, the least rating of the total damage is at most the
sum**, for example in the worst case.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `hS`: factors can be taken out of a rating
* `hA`: the rating of a sum is at most the sum of the ratings
* `l`: the harms with their strengths
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `h`: the policy has the least rating of each harm with a positive strength
* `s`: the state

The result is the inequality. -/
theorem least_total_le (hD : D.Ok) (hS : O.Scales) (hA : O.SubAdds) (l : Harms St)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (h : ∀ x ∈ l, 0 < x.1 → ∀ s,
      O.run (inSet x.2) (fun _ _ => 0) π s = O.least (inSet x.2) s) (s : St) :
    O.least (totalDamage l) s ≤ O.eachLeast l s := by
  refine ((least_le_run hD _ hπ s).trans (run_total_le hD hS hA l hπ s)).trans (le_of_eq ?_)
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x.1) with h0 | h0
  · rw [← h0, NNReal.coe_zero, zero_mul, zero_mul]
  · rw [h x hx h0 s]

/-- **The least rating of the total damage is at least the sum of the least ratings**, if ratings of
sums are at least the sums of the ratings, for example with the mean.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `hS`: factors can be taken out of a rating
* `hA`: the rating of a sum is at least the sum of the ratings
* `l`: the harms with their strengths
* `s`: the state

The result is the inequality. -/
theorem le_least_total (hD : D.Ok) (hS : O.Scales) (hA : O.SuperAdds) (l : Harms St) (s : St) :
    O.eachLeast l s ≤ O.least (totalDamage l) s := by
  obtain ⟨π, hπ, e⟩ := least_reached (O := O) hD (totalDamage l)
  rw [← e s]
  refine le_trans ?_ (le_run_total hD hS hA l hπ s)
  exact List.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (least_le_run hD _ hπ s) x.1.2

end Appraisal

end SafeAgents.Constrained
