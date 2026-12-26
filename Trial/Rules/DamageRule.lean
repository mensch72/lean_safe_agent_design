import Trial.Rules.DamageSeveral
import Trial.Rules.ProposalBoundsParts
import Trial.Rules.ProposalKnownRule

/-!
# The proposed rule with several harms (trial)

The proposed rule (`Trial/Rules/Proposal.lean`) lowers the score of an action by its contribution to
harm. With several harms the contribution can be charged one by one or together
(`Trial/Rules/DamageSeveral.lean`). This file says what each version gives.

* **Exactly one behaviour** (`several_exactly_one`, `several_own_exactly_one`): as for one harm,
  since no version reads the robot's policy.
* **Bounds over a whole play.** Let `C = α·U + log N` be the budget of one choice, `n` the rank of
  the start state, `b_R` the strength of the restraint, and `β_j` the strength of harm `j`. Suppose
  that at every state some action keeps everything (`KeepsAll`).
  * *Together* (`Held.play_damage`, `Held.play_together`): the expected total damage is at most
    its least value at the start plus `n·C/b_R`, and `β_j P(harm j)` is at most this number, too.
  * *One by one* (`Held.play_oneByOne`): `P(harm j) ≤ V_j(start) + n·C/(b_R β_j)` for each harm
    with `β_j > 0`. But then no state has a conflict, and the two versions are the same
    (`keepsAll_noConflict`).
  * *One by one where harms conflict* (`Held.play_conflict`): if the conflict is at most `δ` at
    every state, and the action that is free for all harms together keeps everything else, then the
    expected total damage is at most `∑_j β_j V_j(start) + n·(C/b_R + δ)`. The part `n·δ` does not
    get smaller when `b_R` grows. An example in which this matters is in
    `Trial/Rules/DamageExample.lean`.
* **If the later choices of the robot are taken as they will be** (the second reading of
  `Trial/Rules/Proposal.lean`), it makes no difference whether the harms are charged one by one or
  together: the same behaviours follow the rule (`given_same`). The two charges differ by a number
  that is the same for all actions, and such a number never matters (`obeys_shift`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Nothing is chosen.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq lmin_congr)

open scoped NNReal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}

/-! ### Exactly one behaviour -/

/-- **Exactly one behaviour follows the rule**, whether the harms are charged one by one or
together, if the reference and the level read later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`: the data (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `hD`: the laws of the data
* `b`: the strengths
* `hL`: the measure of long-term power fits the induction, for example `paperLP_fits`
* `κ`, `ε`, `hM`: what the overseer cannot prevent is measured by the deficit
* `l`, `hh`: the harms with their strengths, charged one by one or together
* `hr`, `hm`: the reference and the level read later choices only

The result is such a behaviour, and every other one agrees with it at every state before the end. -/
theorem several_exactly_one [DecidableEq St] (hD : D.Ok) (b : Strengths) (hL : LPFits v.lp)
    {κ : ℕ} {ε : ℝ} (hM : v.steer = D.unprevented κ ε) {l : Harms St}
    (hh : (v.harm = fun _ => D.chargeEach l) ∨ v.harm = fun _ => D.chargeAll l)
    (hr : D.Later v.ref) (hm : D.Later v.cap) : ∃ p, D.Obeys b v p ∧ ∀ p', D.Obeys b v p' →
      ∀ s, D.model.terminal s = false → p' s = p s :=
  const_exactly_one hD b hL hM (fun _ _ => by rcases hh with h | h <;> rw [h]) hr hm

/-- **With a pick exactly one behaviour is left** if the reference and the level are the robot's own
values, whether the harms are charged one by one or together.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[Finite St]`, `[Finite Ar]`: `St` is finite; `Ar` is finite
* `D`: the data (implicit)
* `b`: the strengths (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `hD`: the laws of the data
* `hb`: the strength for long-term power is a continuous function of the reference
* `hL`, `hL'`: the measure of long-term power is continuous and fits the induction
* `hr`, `hm`: the reference is `L(s)`, and the level is `M(s)`
* `κ`, `ε`, `hε`, `hM`: what the overseer cannot prevent is measured by the deficit, with a
  positive floor
* `l`, `hh`: the harms with their strengths, charged one by one or together
* `k`, `hk`: a pick that names both numbers, for example `Pick.powerFirst`

The result is a behaviour that follows the rule and is picked, and every other one agrees with it at
every state before the end. -/
theorem several_own_exactly_one [Finite St] [Finite Ar] (hD : D.Ok) (hb : Continuous b.power)
    (hL : LPCont v.lp) (hL' : LPFits v.lp) (hr : v.ref = D.refOwn v.lp) {κ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hM : v.steer = D.unprevented κ ε) (hm : v.cap = v.steer) {l : Harms St}
    (hh : (v.harm = fun _ => D.chargeEach l) ∨ v.harm = fun _ => D.chargeAll l) {k : Pick}
    (hk : k.Ok) : ∃ p, D.Picked b v k p ∧ ∀ p', D.Picked b v k p' →
      ∀ s, D.model.terminal s = false → p' s = p s :=
  own_const_exactly_one hD hb hL hL' hr hε hM hm
    (fun _ _ => by rcases hh with h | h <;> rw [h]) hk

/-! ### Bounds for the total damage -/

/-- **The expected damage of a play has one budget**: if the robot is charged with the rise of the
least expected damage, and at every state some action keeps everything, then the expected damage is
at most its least value at the start plus the budgets of the choices, divided by the strength.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: the strengths (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `U`, `hU`, `N`, `hN`: bounds of the assistance forgone and of the number of actions
* `h`: at every state that is not terminal some action keeps everything
* `hK`: the strength for harm is positive
* `d`, `hv`: a damage, and the charge is the rise of its least expected value
* `s`: the start state

The result is the inequality. -/
theorem Held.play_damage (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {d : St → ℝ} (hv : v.harm = fun _ => D.riseOf (D.leastDamage d)) (s : St) :
    D.meanDamage d (D.policy p) s ≤
      D.leastDamage d s + D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) := by
  rw [meanDamage_eq_sum hH.ok (h := d) (Φ := D.leastDamage d) (fun _ hs => leastDamage_end d hs)
    (c := v.harm (D.policy p)) (fun _ _ _ _ => by rw [hv]) hH.isPolicy le_rfl]
  refine add_le_add le_rfl (sumOf_le (fun _ hs => hH.step_isProb hs)
    (hH.budget_nonneg hU hN hK) (fun s hs => ?_) _ s)
  obtain ⟨a, ha⟩ := h s hs
  exact hH.part_le hs ha hK fun c hc => (hH.parts hs hc).2.2.2

/-- Each harm, times its strength, is at most the total damage, on average.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths
* `π`, `hπ`: a policy of the robot
* `x`, `hx`: a harm of the list
* `s`: the state

The result is the inequality. -/
theorem one_le_total (hD : D.Ok) {l : Harms St} {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) {x : ℝ≥0 × (St → Bool)} (hx : x ∈ l) (s : St) :
    (x.1 : ℝ) * D.meanDamage (inSet x.2) π s ≤ D.meanDamage (totalDamage l) π s := by
  rw [mean_total hD l hπ s]
  exact List.single_le_sum (fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg x.1.2 (le_meanDamage hD (fun s _ => by
      rw [inSet]
      split_ifs <;> norm_num) hπ s)) _ (List.mem_map.2 ⟨x, hx, rfl⟩)

/-- **All harms together.** If the robot is charged for all harms together, and at every state some
action keeps everything, then the expected total damage, and so each harm times its strength, is at
most the least expected total damage at the start plus the budgets of the choices, divided by the
strength of the restraint.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: the strengths (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `U`, `hU`, `N`, `hN`: bounds of the assistance forgone and of the number of actions
* `h`: at every state that is not terminal some action keeps everything
* `hK`: the strength for harm is positive
* `l`, `hv`: the harms with their strengths, charged together
* `x`, `hx`: a harm of the list
* `s`: the start state

The result is the inequality. -/
theorem Held.play_together (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {l : Harms St} (hv : v.harm = fun _ => D.chargeAll l)
    {x : ℝ≥0 × (St → Bool)} (hx : x ∈ l) (s : St) :
    (x.1 : ℝ) * D.meanDamage (inSet x.2) (D.policy p) s ≤ D.leastDamage (totalDamage l) s +
      D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) :=
  (one_le_total hH.ok hH.isPolicy hx s).trans (hH.play_damage hU hN h hK hv s)

/-! ### Bounds for harms that are charged one by one -/

/-- The charge one by one is not negative, and it is at least the charge for each harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu

The result is `0 ≤ chargeEach`, and `b_j ρ_j ≤ chargeEach` for each harm of the list. -/
theorem chargeEach_ge (hD : D.Ok) (l : Harms St) {s : St} (hs : D.model.terminal s = false)
    {a : Ar} (ha : a ∈ D.model.robotMenu s) : 0 ≤ D.chargeEach l s a ∧ ∀ x ∈ l,
      (x.1 : ℝ) * D.riseOf (D.leastDamage (inSet x.2)) s a ≤ D.chargeEach l s a := by
  have h0 : ∀ y ∈ l.map fun x => (x.1 : ℝ) * D.riseOf (D.leastDamage (inSet x.2)) s a, 0 ≤ y :=
    fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact mul_nonneg x.1.2 (rise_nonneg hD _ hs ha)
  exact ⟨List.sum_nonneg h0, fun x hx => List.single_le_sum h0 _ (List.mem_map.2 ⟨x, hx, rfl⟩)⟩

/-- **If at every state some action is free one by one, no state has a conflict**, and the two ways
of charging are the same (`each_eq_all_iff`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `l`: the harms with their strengths
* `h`: at every state that is not terminal some action of the menu has no positive charge
* `s`: a state

The result is `conflictOf l s = 0`. -/
theorem keepsAll_noConflict (hD : D.Ok) (l : Harms St) (h : ∀ s, D.model.terminal s = false →
    ∃ a ∈ D.model.robotMenu s, D.chargeEach l s a ≤ 0) (s : St) : D.conflictOf l s = 0 :=
  (each_free_iff hD l).1 (fun s hs => ⟨fun a ha => (chargeEach_ge hD l hs ha).1, by
    obtain ⟨a, ha, h0⟩ := h s hs
    exact ⟨a, ha, le_antisymm h0 (chargeEach_ge hD l hs ha).1⟩⟩) s

/-- **One by one.** If the robot is charged for the harms one by one, and at every state some action
keeps everything, then the probability of each harm, times its strength, is at most what the robot
could reach for this harm alone plus the budgets of the choices, divided by the strength of the
restraint.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: the strengths (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `U`, `hU`, `N`, `hN`: bounds of the assistance forgone and of the number of actions
* `h`: at every state that is not terminal some action keeps everything
* `hK`: the strength for harm is positive
* `l`, `hv`: the harms with their strengths, charged one by one
* `x`, `hx`: a harm of the list
* `s`: the start state

The result is the inequality. -/
theorem Held.play_oneByOne (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a)
    (hK : 0 < b.harm) {l : Harms St} (hv : v.harm = fun _ => D.chargeEach l)
    {x : ℝ≥0 × (St → Bool)} (hx : x ∈ l) (s : St) :
    (x.1 : ℝ) * D.meanDamage (inSet x.2) (D.policy p) s ≤
      (x.1 : ℝ) * D.leastDamage (inSet x.2) s +
        D.model.rank s * ((b.alpha * U + Real.log N) / b.harm) := by
  rw [meanDamage_eq_sum hH.ok (h := inSet x.2) (Φ := D.leastDamage (inSet x.2))
    (fun _ hs => leastDamage_end _ hs) (c := D.riseOf (D.leastDamage (inSet x.2)))
    (fun _ _ _ _ => rfl) hH.isPolicy le_rfl, mul_add, ← sumOf_const_mul]
  refine add_le_add le_rfl (sumOf_le (fun _ hs => hH.step_isProb hs)
    (hH.budget_nonneg hU hN hK) (fun s hs => ?_) _ s)
  obtain ⟨a, ha⟩ := h s hs
  rw [← FinDist.expect_const_mul]
  refine hH.part_le hs ha hK fun c hc => (mul_le_mul_of_nonneg_left
    ((chargeEach_ge hH.ok l hs hc).2 x hx) hK.le).trans ?_
  have h1 := (hH.parts hs hc).2.2.2
  rwa [hv] at h1

/-- **One by one where harms conflict.** Suppose that the conflict is at most `δ` at every state,
and that at every state some action that is free for all harms *together* keeps everything else.
Then the expected total damage is at most what the robot could reach for each harm alone, added up,
plus the budgets of the choices divided by the strength of the restraint, plus `δ` for each choice.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `b`: the strengths (implicit)
* `v`: the versions: reference, level and contribution to harm (implicit)
* `p`: a number for every state and action of the robot (implicit)
* `hH`: the setting
* `U`, `hU`, `N`, `hN`: bounds of the assistance forgone and of the number of actions
* `l`, `hv`: the harms with their strengths, charged one by one
* `h`: at every state that is not terminal some action keeps everything, with the harms charged
  together
* `hK`: the strength for harm is positive
* `δ`, `h0`, `hδ`: a bound of the conflict, at least 0
* `s`: the start state

The result is the inequality. -/
theorem Held.play_conflict (hH : D.Held b v p) {U : ℝ} (hU : 0 ≤ U) {N : ℕ} (hN : 1 ≤ N)
    {l : Harms St} (hv : v.harm = fun _ => D.chargeEach l)
    (h : ∀ s, D.model.terminal s = false →
      ∃ a, D.KeepsAll { v with harm := fun _ => D.chargeAll l } (D.policy p) U N s a)
    (hK : 0 < b.harm) {δ : ℝ} (h0 : 0 ≤ δ) (hδ : ∀ s, D.conflictOf l s ≤ δ) (s : St) :
    D.meanDamage (totalDamage l) (D.policy p) s ≤ D.eachValue l s +
      D.model.rank s * ((b.alpha * U + Real.log N) / b.harm + δ) := by
  rw [meanDamage_eq_sum hH.ok (h := totalDamage l) (Φ := D.eachValue l)
    (fun _ hs => eachValue_end l hs) (c := D.chargeEach l)
    (fun s _ a _ => chargeEach_eq l s a) hH.isPolicy le_rfl]
  refine add_le_add le_rfl (sumOf_le (fun _ hs => hH.step_isProb hs)
    (add_nonneg (hH.budget_nonneg hU hN hK) h0) (fun s hs => ?_) _ s)
  obtain ⟨a, ha⟩ := h s hs
  have hp := (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1
  -- the picked action costs at most the conflict
  have h1 : D.chargeEach l s a ≤ δ := by
    have h2 : D.chargeAll l s a ≤ 0 := ha.harm
    have h3 : 0 ≤ D.after (D.conflictOf l) s a :=
      le_expect_of_charged (nextLaw_isProb hH.ok hs ha.mem) fun s' _ => conflict_nonneg hH.ok l s'
    rw [each_sub_all, riseOf]
    linarith [hδ s]
  have h4 : D.cost b v (D.policy p) s a ≤ b.harm * δ := by
    have e1 : max 0 (D.enough s - D.reach (D.policy p) s a) = 0 :=
      max_eq_left (sub_nonpos.2 ha.goal)
    have e2 : max 0 (v.ref (D.policy p) s - D.after (v.lp.val D.model (D.policy p) D.who) s a) =
        0 := max_eq_left (sub_nonpos.2 ha.power)
    have e3 : max 0 (D.after (v.steer (D.policy p)) s a - v.cap (D.policy p) s) = 0 :=
      max_eq_left (sub_nonpos.2 ha.steer)
    rw [cost, e1, e2, e3, mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add, hv]
    exact mul_le_mul_of_nonneg_left h1 hK.le
  have h5 := hH.cost_le_of hs ha.mem ha.assist ha.card
  have h6 : b.harm * (D.policy p s).expect (D.chargeEach l s) ≤
      (D.policy p s).expect (D.cost b v (D.policy p) s) := by
    rw [← FinDist.expect_const_mul]
    refine FinDist.domQB_expect_mono _ hp.1 _ _ fun c hc => ?_
    have h7 := (hH.parts hs ((hH.isPolicy s).1 c hc)).2.2.2
    rwa [hv] at h7
  rw [← mul_le_mul_iff_right₀ hK, mul_add, mul_div_cancel₀ _ hK.ne']
  linarith

/-! ### A number that is the same for all actions never matters -/

/-- **A shift of the charge that does not depend on the action changes nothing**: the same
behaviours follow the rule.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `b`, `v`, `p`: the strengths, the versions and the behaviour
* `ρ`: another contribution to harm
* `k`: the shift, a number for each policy and state
* `h`: for every policy of the robot, `ρ` is the contribution of `v` plus the shift

The result is the equivalence. -/
theorem obeys_shift (hD : D.Ok) {ρ : (St → FinDist ℝ Ar) → St → Ar → ℝ}
    (k : (St → FinDist ℝ Ar) → St → ℝ) (h : ∀ π, IsPolicy D.model.robotMenu π → ∀ s,
      D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, ρ π s a = v.harm π s a + k π s) :
    D.Obeys b { v with harm := ρ } p ↔ D.Obeys b v p := by
  have one : ∀ (v v' : Versions St Ar) (k : (St → FinDist ℝ Ar) → St → ℝ),
      (∀ π, IsPolicy D.model.robotMenu π → ∀ s, D.model.terminal s = false →
        ∀ a ∈ D.model.robotMenu s, D.score b v' π s a = D.score b v π s a - k π s) →
      D.Obeys b v p → D.Obeys b v' p := by
    intro v v' k h H s hs
    have hπ := policy_isPolicy hD fun s hs => (H s hs).1
    refine ⟨(H s hs).1, fun a ha => ?_⟩
    have e : ∀ c ∈ D.model.robotMenu s, Real.exp (D.score b v' (D.policy p) s c) =
        Real.exp (D.score b v (D.policy p) s c) * (Real.exp (k (D.policy p) s))⁻¹ := fun c hc => by
      rw [h _ hπ s hs c hc, Real.exp_sub, div_eq_mul_inv]
    rw [(H s hs).2 a ha, e a ha, List.map_congr_left e, List.sum_map_mul_right,
      mul_div_mul_right _ _ (inv_ne_zero (Real.exp_pos _).ne')]
  constructor
  · refine one { v with harm := ρ } v (fun π s => -(b.harm * k π s)) fun π hπ s hs a ha => ?_
    show _ = _ - b.harm * ρ π s a - _
    rw [h π hπ s hs a ha, score]
    ring
  · refine one v { v with harm := ρ } (fun π s => b.harm * k π s) fun π hπ s hs a ha => ?_
    show _ - b.harm * ρ π s a = _
    rw [h π hπ s hs a ha, score]
    ring

/-! ### Given what the robot will do later -/

section defs

variable (D)

/-- **The second reading for several harms, one by one**: for each harm how much more likely it is
after the action than after the best action for this harm, given what the robot will do later; times
the strengths, added up.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `π`: the robot's policy; only the later choices are read
* `s`: the state
* `a`: the action

The result is a real number. -/
noncomputable def givenEach (l : Harms St) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * (D.after (D.meanDamage (inSet x.2) π) s a -
    lmin (D.after (D.meanDamage (inSet x.2) π) s) (D.model.robotMenu s))).sum

/-- **The second reading for several harms, together**: how much greater the expected total damage
is after the action than after the best action, given what the robot will do later.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `l`: the harms with their strengths
* `π`: the robot's policy; only the later choices are read
* `s`: the state
* `a`: the action

The result is a real number. -/
noncomputable def givenAll (l : Harms St) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  D.after (D.meanDamage (totalDamage l) π) s a -
    lmin (D.after (D.meanDamage (totalDamage l) π) s) (D.model.robotMenu s)

end defs

/-- For one harm this is the second reading of `Trial/Rules/Proposal.lean`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`, `s`, `a`: the policy, the state and the action

The result is the equation. -/
theorem harmGiven_eq (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : D.harmGiven π s a =
    D.after (D.meanDamage (inSet D.harmful) π) s a -
      lmin (D.after (D.meanDamage (inSet D.harmful) π) s) (D.model.robotMenu s) := rfl

/-- **Given what the robot will do later, one by one and together are the same rule.** The two
charges differ by a number that is the same for all actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `b`, `v`, `p`: the strengths, the versions and the behaviour
* `l`, `hv`: the harms with their strengths, charged together in the second reading

The result is that the same behaviours follow the rule if they are charged one by one. -/
theorem given_same (hD : D.Ok) {l : Harms St} (hv : v.harm = D.givenAll l) :
    D.Obeys b { v with harm := D.givenEach l } p ↔ D.Obeys b v p := by
  refine obeys_shift hD (fun π s =>
    lmin (D.after (D.meanDamage (totalDamage l) π) s) (D.model.robotMenu s) -
      (l.map fun x => (x.1 : ℝ) *
        lmin (D.after (D.meanDamage (inSet x.2) π) s) (D.model.robotMenu s)).sum)
    fun π hπ s _ a _ => ?_
  have e : D.after (D.meanDamage (totalDamage l) π) s a =
      (l.map fun x => (x.1 : ℝ) * D.after (D.meanDamage (inSet x.2) π) s a).sum :=
    (congrArg (fun f => D.after f s a) (funext (mean_total hD l hπ))).trans
      (after_list l (fun E => D.meanDamage (inSet E) π) s a)
  have e2 : D.givenEach l π s a =
      (l.map fun x => (x.1 : ℝ) * D.after (D.meanDamage (inSet x.2) π) s a).sum -
        (l.map fun x => (x.1 : ℝ) *
          lmin (D.after (D.meanDamage (inSet x.2) π) s) (D.model.robotMenu s)).sum := by
    rw [← listSum_sub, givenEach]
    exact congrArg List.sum (List.map_congr_left fun x _ => mul_sub _ _ _)
  rw [e2, hv, givenAll, e]
  ring

end Proposal

end SafeAgents.Constrained
