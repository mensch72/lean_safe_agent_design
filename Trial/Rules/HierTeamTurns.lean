import Trial.Rules.HierTeamPlay

/-!
# If the robots take turns, each follows the rule for one robot

A check of the definitions of `Trial/Rules/HierTeam.lean`. If in every situation all robots but one
have a single action, then the rule of the team (contribution to harm by the forecast) says the
same as the rule for one robot (`SafeAgents/Rules/HierProposal.lean`, with the first reading of
harm), applied at each situation to the robot whose turn it is.

* `meanIf_single`: then the mean over what the others do is the value at the one joint action that
  is possible.
* `score_single`: the score of an action is the one of the rule for one robot.
* **`charges_single`**: all three ways to count the contribution to harm (by the forecast, with
  help, by an arrangement with the least chance of harm) are the same.
* **`obeys_turns`**: a behaviour follows the rule of the team if and only if in every situation it
  solves the rule for the robot whose turn it is. **`obeys_one`**: with one robot alone it is the
  rule for one robot.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace Constrained

variable {Rb A : Type} [Fintype Rb] [DecidableEq Rb] {t : Rb → Finset A}

/-- If all robots but one have a single action, a joint action is an action of this one robot.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `i`: the robot (implicit)
* `b`, `hb`: the only action of each other robot
* `a`: a joint action; it is on the menus where this is needed (implicit)

The result is an equivalence. -/
theorem mem_single {i : Rb} {b : Rb → A} (hb : ∀ j, j ≠ i → t j = {b j}) {a : Rb → A} :
    a ∈ Fintype.piFinset t ↔ ∃ x ∈ t i, a = Function.update b i x := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨a i, h i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      have h1 := h j
      rwa [hb j hj, Finset.mem_singleton] at h1
  · rintro ⟨x, hx, rfl⟩ j
    by_cases hj : j = i
    · subst hj
      rwa [Function.update_self]
    · rw [Function.update_of_ne hj, hb j hj]
      exact Finset.mem_singleton_self _

/-- If all robots but one have a single action, a sum over the joint actions is one over the actions
of this robot.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `i`, `b`, `hb`: as in `mem_single`
* `f`: a number for each joint action

The result is an equation. -/
theorem sum_single {i : Rb} {b : Rb → A} (hb : ∀ j, j ≠ i → t j = {b j}) (f : (Rb → A) → ℝ) :
    ∑ a ∈ Fintype.piFinset t, f a = ∑ x ∈ t i, f (Function.update b i x) := by
  refine Finset.sum_nbij' (fun a => a i) (fun x => Function.update b i x) (fun a ha => ?_)
    (fun x hx => ?_) (fun a ha => ?_) (fun x _ => ?_) fun a ha => ?_
  · exact Fintype.mem_piFinset.1 ha i
  · exact (mem_single hb).2 ⟨x, hx, rfl⟩
  · obtain ⟨x, _, rfl⟩ := (mem_single hb).1 ha
    simp only [Function.update_self]
  · exact Function.update_self ..
  · obtain ⟨x, _, rfl⟩ := (mem_single hb).1 ha
    simp only [Function.update_self]

variable [DecidableEq A]

omit [DecidableEq A] in
/-- If all robots but one have a single action, the probability of a joint action is that of this
robot's action.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `i`, `b`, `hb`: as in `mem_single`
* `q`, `hq`: what the robots do: probabilities for each of them
* `x`: its action

The result is an equation. -/
theorem joint_single {q : Rb → A → ℝ} (hq : q ∈ lawsOf t) {i : Rb} {b : Rb → A}
    (hb : ∀ j, j ≠ i → t j = {b j}) (x : A) : joint q (Function.update b i x) = q i x := by
  unfold joint
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
  rw [prod_eq_one fun j hj => ?_, mul_one]
  have hj' := Finset.ne_of_mem_erase hj
  rw [Function.update_of_ne hj']
  have h := lawsOf_sum hq j
  rwa [hb j hj', Finset.sum_singleton] at h

/-- **If the others have a single action, the mean over what they do** is the value at the one joint
action that is possible.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `i`, `b`, `hb`: as in `mem_single`
* `q`, `hq`: what the robots do: probabilities for each of them
* `x`, `hx`: its action
* `f`: a number for each joint action

The result is an equation. -/
theorem meanIf_single {q : Rb → A → ℝ} (hq : q ∈ lawsOf t) {i : Rb} {b : Rb → A}
    (hb : ∀ j, j ≠ i → t j = {b j}) {x : A} (hx : x ∈ t i) (f : (Rb → A) → ℝ) :
    meanIf t q i x f = f (Function.update b i x) := by
  unfold meanIf
  rw [sum_single hb, Finset.sum_eq_single_of_mem x hx fun y _ hy => ?_]
  · rw [joint_single (withAct_mem hq hx) hb]
    simp [withAct]
  · rw [joint_single (withAct_mem hq hx) hb]
    simp [withAct, hy]

/-- **If the others have a single action, all three ways to count the contribution to harm are the
same**: how much the action adds to the least chance of harm.

* `Rb`, `A`: the robots; their actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `t`: the menu of each robot (implicit)
* `V`: the chance of harm after each joint action
* `q`, `hq`: what the robots do: probabilities for each of them
* `i`: the robot (implicit)
* `b`, `hb`: the only action of each other robot
* `x`, `hx`: its action
* `c`, `hc`, `h`: an arrangement on the menus with the least chance of harm

The result consists of three equations. -/
theorem charges_single (V : (Rb → A) → ℝ) {q : Rb → A → ℝ} (hq : q ∈ lawsOf t) {i : Rb} {b : Rb → A}
    (hb : ∀ j, j ≠ i → t j = {b j}) {x : A} (hx : x ∈ t i) {c : Rb → A}
    (hc : c ∈ Fintype.piFinset t) (h : V c = leastJoint t V) :
    chargeGiven t V q i x = V (Function.update b i x) - leastJoint t V ∧
      chargeHelped t V i x = V (Function.update b i x) - leastJoint t V ∧
        chargeArranged t V c i x = V (Function.update b i x) - leastJoint t V := by
  have ht : ∀ j, (t j).Nonempty := fun j => ⟨c j, Fintype.mem_piFinset.1 hc j⟩
  have hm : Function.update b i x ∈ Fintype.piFinset t := (mem_single hb).2 ⟨x, hx, rfl⟩
  have hs : ∀ a ∈ Fintype.piFinset t, ∀ y, Function.update a i y = Function.update b i y :=
    fun a ha y => by
      obtain ⟨z, _, rfl⟩ := (mem_single hb).1 ha
      exact Function.update_idem ..
  have hc' : Function.update c i (c i) = c := Function.update_eq_self ..
  refine ⟨?_, le_antisymm ?_ (le_chargeHelped V ht hx fun a ha e => ?_), le_antisymm ?_ ?_⟩
  · have h3 := dueToOthers_eq_zero_of_single V hq (ht i) fun j hj => ⟨b j, hb j hj⟩
    unfold dueToOthers at h3
    unfold chargeGiven
    rw [sub_eq_zero.1 h3, meanIf_single hq hb hx]
  · have h1 := chargeHelped_le V hm i
    rwa [Function.update_self] at h1
  · obtain ⟨z, _, rfl⟩ := (mem_single hb).1 ha
    rw [Function.update_self] at e
    rw [e]
  · refine max_le (sub_nonneg.2 (leastJoint_le V hm)) (Responsibility.lmax_le _
      (Finset.toList_eq_nil.not.2 (Finset.Nonempty.ne_empty ⟨c, hc⟩)) fun a ha => ?_)
    have ha' := Finset.mem_toList.1 ha
    rw [hs a ha' x, hs a ha' (c i), ← hs c hc (c i), hc', h]
  · have h1 := sub_le_chargeArranged V hc c i x
    rwa [hc', hs c hc x, h] at h1

end Constrained

namespace Team

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype H]

/-- **If the others have a single action, the score of a robot is that of the rule for one robot.**

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `P`: what the robots do together in all situations; it consists of probabilities
* `s`: the situation; it is one with a choice where this is needed (implicit)
* `hs`: it is one with a choice
* `q`: what the robots do now; where there are two of them, only robot `i` differs (implicit)
* `hq`: the choices are probabilities on the menus
* `i`: the robot (implicit)
* `b`, `hb`: the only action of each other robot
* `x`, `hx`: its action

The result is an equation. -/
theorem score_single (hT : T.Ok) {κ : ℕ} {ε : ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} (P : Sit ι St → (Rb → Act) → ℝ)
    {s : Sit ι St} (hs : T.hier.Moves s) {q : Rb → Act → ℝ} (hq : q ∈ lawsOf (T.menu s)) {i : Rb}
    {b : Rb → Act} (hb : ∀ j, j ≠ i → T.menu s j = {b j}) {x : Act} (hx : x ∈ T.menu s i) :
    T.score κ ε T.harmNow r m P s q i x = ((T.robot i).theRule (T.strengths i) κ ε
      (T.robot i).harmLeast (r i) (m i)).score P s (Function.update b i x) := by
  have h1 : T.ownQ P s q i x = T.hier.Q P s (Function.update b i x) := by
    rw [OpenHier.Q_eq_mean hT.hier P hs, ownQ, meanIf_single hq hb hx]
    rfl
  have h2 : T.harmNow P s q i x = (T.robot i).harmLeast P s (Function.update b i x) := by
    have h3 := dueToOthers_eq_zero_of_single (T.table i s) hq (hT.menu_nonempty hs i)
      fun j hj => ⟨b j, hb j hj⟩
    unfold dueToOthers at h3
    unfold harmNow chargeGiven
    rw [sub_eq_zero.1 h3, leastJoint_table hT hs i, meanIf_single hq hb hx]
    rfl
  show T.score κ ε T.harmNow r m P s q i x = OpenHier.limitScore T.hier _ _ _ _ _ _ P s _
  unfold score cost OpenHier.limitScore HierProposal.rest
  rw [h1, h2, meanIf_single hq hb hx, meanIf_single hq hb hx, meanIf_single hq hb hx]
  ring

variable [DecidableEq (Sit ι St)]

/-- **If the robots take turns, the rule of the team is the rule for one robot, applied to the robot
whose turn it is.**

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `who`, `ht`: the robot whose turn it is; all others have a single action
* `p`: the behaviour of all robots (implicit)
* `hp`: it consists of probabilities

The result is an equivalence. -/
theorem obeys_turns (hT : T.Ok) {κ : ℕ} {ε : ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {who : Sit ι St → Rb}
    (ht : ∀ s, T.hier.Moves s → ∀ j, j ≠ who s → ∃ a, T.menu s j = {a})
    {p : Sit ι St → Rb → Act → ℝ} (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) :
    T.Obeys κ ε T.harmNow r m p ↔ ∀ s, T.hier.Moves s →
      ((T.robot (who s)).theRule (T.strengths (who s)) κ ε (T.robot (who s)).harmLeast (r (who s))
        (m (who s))).SolvesAt (together p) s := by
  rw [obeys_iff]
  refine forall_congr' fun s => imp_congr_right fun hs => ?_
  have hq := hp s hs
  obtain ⟨b, hb⟩ : ∃ b : Rb → Act, ∀ j, j ≠ who s → T.menu s j = {b j} := by
    obtain ⟨a, _⟩ := hT.menu_nonempty hs (who s)
    have h : ∀ j, ∃ c, j ≠ who s → T.menu s j = {c} := fun j => by
      by_cases hj : j = who s
      · exact ⟨a, fun h => absurd hj h⟩
      · obtain ⟨c, hc⟩ := ht s hs j hj
        exact ⟨c, fun _ => hc⟩
    exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩
  have hsum : ∀ σ : (Rb → Act) → ℝ, ((T.hier.base.menuAt s).toList.map fun a =>
      Real.exp (σ a)).sum = ∑ c ∈ T.menu s (who s), Real.exp (σ (Function.update b (who s) c)) :=
    fun σ => by rw [Finset.sum_map_toList, hT.menu s hs, sum_single hb]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hT.laws hs hq, fun a ha => ?_⟩
    have ha' : a ∈ Fintype.piFinset (T.menu s) := hT.menu s hs ▸ Finset.mem_toList.1 ha
    obtain ⟨x, hx, rfl⟩ := (mem_single hb).1 ha'
    refine (joint_single hq hb x).trans ((h (who s) x hx).trans ?_)
    refine (congrArg₂ (· / ·) (congrArg Real.exp (score_single hT _ hs hq hb hx))
      (sum_congr rfl fun c hc => congrArg Real.exp (score_single hT _ hs hq hb hc))).trans ?_
    exact congrArg _ (hsum _).symm
  · rintro ⟨-, h⟩
    refine ⟨hq, fun i x hx => ?_⟩
    by_cases hi : i = who s
    · subst hi
      have hx' : Function.update b (who s) x ∈ (T.hier.base.menuAt s).toList :=
        Finset.mem_toList.2 (hT.menu s hs ▸ (mem_single hb).2 ⟨x, hx, rfl⟩)
      refine (joint_single hq hb x).symm.trans ((h _ hx').trans ?_)
      refine (congrArg (_ / ·) (hsum _)).trans ?_
      exact (congrArg₂ (· / ·) (congrArg Real.exp (score_single hT _ hs hq hb hx))
        (sum_congr rfl fun c hc => congrArg Real.exp (score_single hT _ hs hq hb hc))).symm
    · rw [hb i hi, Finset.mem_singleton] at hx
      subst hx
      have h1 := lawsOf_sum hq i
      rw [hb i hi, Finset.sum_singleton] at h1
      rw [hb i hi, Finset.sum_singleton, h1, div_self (Real.exp_pos _).ne']

/-- **With one robot the rule of the team is the rule for one robot.**

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype H]`, `[DecidableEq (Sit ι St)]`, `hT`, `κ`, `ε`, `r`, `m`, `p`, `hp`: as in
  `obeys_turns`
* `[Unique Rb]`: there is exactly one robot

The result is an equivalence. -/
theorem obeys_one [Unique Rb] (hT : T.Ok) {κ : ℕ} {ε : ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Rb → Act → ℝ}
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) :
    T.Obeys κ ε T.harmNow r m p ↔ ((T.robot default).theRule (T.strengths default) κ ε
      (T.robot default).harmLeast (r default) (m default)).Follows (together p) :=
  obeys_turns hT (who := fun _ => default)
    (fun _ _ j hj => absurd (Unique.eq_default j) hj) hp

end Team

end SafeAgents
