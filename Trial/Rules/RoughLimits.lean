import SafeAgents.Rules.HierWorstRule
import Trial.Rules.HierTeamPlay
import Trial.Rules.RoughFixed
import Trial.Rules.RoughWorld

/-!
# What a robot's limits promise in the world if its model is only roughly right

A robot that assists within limits keeps them in the means of its own model
(`SafeAgents/Rules/HierWorstRule.lean`, `Trial/Rules/HierTeamPlay.lean`). Here the same robot acts
in a world that its model describes only roughly (`Trial/Rules/RoughWorld.lean`).
`HierProposal.KeepsLimits` collects what the theorems ask of the robot: it follows its rule, in
every situation with a choice some action breaks no limit, and no other action is worth more than
`U` more to it. Write `C = α U + ln n₀` for menus of at most `n₀` actions, `k` for the number of
choices, `n` for the number of steps, and `b` for the strength of the limit in question.

* The chance of the harm in the world is at most the least chance in the model plus `k C/b`, plus
  `1 − (1 − δ)^n` if the model misplaces at most the chance `δ` in each step
  (`KeepsLimits.harm_world`). If no chance in the world is more than `2^e` times the one in the
  model, the first two terms are multiplied by `2^(n e)` instead (`KeepsLimits.harm_world_upto`), so
  a small bound stays small.
* For long-term power and for what the overseer can no longer prevent the extra term is the same one
  times the range of the values (`KeepsLimits.power_world`, `KeepsLimits.steer_world`). With
  factors, long-term power loses only `n e/η` more, whatever its range
  (`KeepsLimits.power_world_upto`).
* Any other conduct, also one that knows the world and the whole past, leaves at least the chance of
  harm that the robot leaves, less `k C/b + 2 (1 − (1 − δ)^n)` (`KeepsLimits.harm_against`).
* A robot that prepares for the worst of several models has no error term at all, as long as in each
  step one of these models is right (`KeepsLimits.harm_worst_world`, `nearWorst_of_models`).
* The world can be a second hierarchy whose numbers are near those of the model in the sense of
  `Rough.Near` (`KeepsLimits.harm_true`, `KeepsLimits.power_true`). Then long-term power is the one
  that this second hierarchy measures.

The term `1 − (1 − δ)^n` cannot be improved: `Pile.error_attained` in
`Trial/Rules/RoughTables.lean`. How far the metric's own rule is off if the model is only roughly
right is another question: `Trial/Rules/RoughFixed.lean`, `Trial/Rules/RoughGrowsWorld.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained
open HierProposal (meanAct)
open Responsibility (lmin lmax)

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-- What one choice may cost in all limits together: the weight of assistance times what an action
that breaks no limit can lose in assistance, plus the logarithm of the number of actions.

* `b`: the strengths of the parts of the rule
* `U`: how much more another action can be worth to the robot at most
* `n`: a bound on the number of actions

The result is a real. -/
noncomputable def budget (b : Strengths) (U : ℝ) (n : ℕ) : ℝ := b.alpha * U + Real.log n

/-- **The robot keeps to its limits**: it follows the rule, by its model, and wherever it chooses
some action breaks no limit and assists by at most `U` less than any other one.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer
* `D`: the data of the rule; it is lawful where this is needed
* `[Fintype H]`: finitely many players
* `b`: the strengths of the parts of the rule
* `p`: the behaviour
* `U`, `n`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions

The result is a proposition. -/
structure KeepsLimits [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (U : ℝ) (n : ℕ) : Prop where
  /-- it follows the rule within limits -/
  obeys : D.Obeys b κ ε harm r m p
  /-- some action breaks no limit -/
  action : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε harm r m p U n s a
  /-- no strength is negative -/
  strengths : Team.NonnegStrengths b
  /-- no contribution to harm is negative -/
  contribution : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ harm p s a
  /-- the loss in assistance is counted as a number that is not negative -/
  loss : 0 ≤ U
  /-- there is an action -/
  count : 1 ≤ n

variable {D} [Fintype H] {b : Strengths} {κ : ℕ} {ε : ℝ}
  {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
  {p : Sit ι St → Ar → ℝ} {U : ℝ} {j : ℕ}

/-! ### One choice, by the model -/

/-- The chances of the actions are chances.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`: as in `KeepsLimits`
* `j`: how much more another action can be worth to the robot at most, and a bound on the number of
  its actions (implicit)
* `h`: the behaviour of the robot, which keeps these limits

The result says that the behaviour consists of probabilities on the menus. -/
theorem KeepsLimits.laws (h : D.KeepsLimits b κ ε harm r m p U j) : D.hier.Laws p :=
  fun s hs => (h.obeys s hs).1

/-- The budget of a choice is not negative.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`: as in `KeepsLimits`
* `j`: how much more another action can be worth to the robot at most, and a bound on the number of
  its actions (implicit)
* `h`: the behaviour of the robot, which keeps these limits

The result is an inequality. -/
theorem KeepsLimits.budget_nonneg (h : D.KeepsLimits b κ ε harm r m p U j) : 0 ≤ budget b U j :=
  add_nonneg (mul_nonneg h.strengths.alpha h.loss) (Real.log_natCast_nonneg j)

/-- **One limit at one choice**: what counts in the costs with the strength `β` costs at most the
budget divided by `β`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`: as in `KeepsLimits`
* `j`: how much more another action can be worth to the robot at most, and a bound on the number of
  its actions (implicit)
* `h`: the behaviour of the robot, which keeps these limits
* `s`: the situation (implicit)
* `hs`: a choice is due in it
* `β`, `hβ`: a positive number
* `ℓ`, `hℓ`: a number for each action, of which `β` times is part of what the limits charge

The result is an inequality. -/
theorem KeepsLimits.mean_part_le (h : D.KeepsLimits b κ ε harm r m p U j) {s : Sit ι St}
    (hs : D.hier.Moves s) {β : ℝ} (hβ : 0 < β) {ℓ : Ar → ℝ}
    (hℓ : ∀ a ∈ D.hier.base.menuAt s, β * ℓ a ≤ D.cost b κ ε harm r m p s a) :
    meanAct (D.hier.base.menuAt s) (p s) ℓ ≤ budget b U j / β := by
  obtain ⟨a, ha⟩ := h.action s hs
  have h1 := cost_le h.strengths.alpha h.strengths.harm h.obeys hs ha
  have h2 := OpenHier.meanAct_mono (h.laws s hs) (f := fun a => β * ℓ a + 0 * 0)
    (g := D.cost b κ ε harm r m p s) fun a ha => by linarith [hℓ a ha]
  rw [OpenHier.meanAct_lin _ _ ℓ (fun _ => 0), zero_mul, add_zero] at h2
  rw [le_div_iff₀ hβ, budget]
  linarith

/-- The parts of the costs are not negative, so each of them is at most the whole.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`: as in `KeepsLimits`
* `j`: how much more another action can be worth to the robot at most, and a bound on the number of
  its actions (implicit)
* `h`: the behaviour of the robot, which keeps these limits
* `s`: the situation (implicit)
* `hs`: a choice is due in it
* `a`, `ha`: an action of the menu

The result is a list of three inequalities. -/
theorem KeepsLimits.parts (h : D.KeepsLimits b κ ε harm r m p U j) {s : Sit ι St}
    (hs : D.hier.Moves s) {a : Ar} (ha : a ∈ D.hier.base.menuAt s) :
    b.power (r p s) * max 0 (r p s - D.hier.Q p s a) ≤ D.cost b κ ε harm r m p s a ∧
      b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) ≤ D.cost b κ ε harm r m p s a ∧
        b.harm * harm p s a ≤ D.cost b κ ε harm r m p s a := by
  have h1 := mul_nonneg h.strengths.aspire (le_max_left 0 (D.enough s - D.reach p s a))
  have h2 := mul_nonneg (h.strengths.power (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
  have h3 := mul_nonneg h.strengths.steer
    (le_max_left 0 (D.unpreventedAfter κ ε p s a - m p s))
  have h4 := mul_nonneg h.strengths.harm (h.contribution s hs a ha)
  rw [cost]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Harm at one choice**: the least chance of harm that the robot can still reach rises by at most
the budget divided by the strength of this limit.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `r`, `m`: the limits: the exponent and the floor in the measure of what the overseer can
  no longer prevent, and the references for long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`: as in `KeepsLimits`
* `j`: how much more another action can be worth to the robot at most, and a bound on the number of
  its actions (implicit)
* `h`: the behaviour of the robot, which keeps these limits
* `hb`: this limit is switched on
* `s`: the situation (implicit)
* `hs`: a choice is due in it

The result is an inequality. -/
theorem KeepsLimits.harm_step (h : D.KeepsLimits b κ ε D.harmLeast r m p U j) (hb : 0 < b.harm)
    {s : Sit ι St} (hs : D.hier.Moves s) :
    meanAct (D.hier.base.menuAt s) (p s) (D.hier.after D.leastHarm s) ≤
      D.leastHarm s + budget b U j / b.harm := by
  have h1 := h.mean_part_le hs hb (ℓ := D.harmLeast p s) fun a ha => (h.parts hs ha).2.2
  have h2 : meanAct (D.hier.base.menuAt s) (p s) (D.harmLeast p s) =
      meanAct (D.hier.base.menuAt s) (p s) (D.hier.after D.leastHarm s) - D.leastHarm s := by
    have h3 := OpenHier.meanAct_lin (D.hier.base.menuAt s) (p s) (D.hier.after D.leastHarm s)
      (fun _ => 1) 1 (-D.leastHarm s)
    rw [OpenHier.meanAct_const (h.laws s hs)] at h3
    rw [show D.harmLeast p s = fun a => 1 * D.hier.after D.leastHarm s a + -D.leastHarm s * 1 from
      funext fun a => by
        show D.hier.after D.leastHarm s a - D.leastHarm s = _
        ring, h3]
    ring
  linarith

/-- **Power at one choice**: the long-term power of all, as it is after the action by the rule's own
measure, is on average at most the budget divided by the strength of this limit below the present
one.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`: as in `KeepsLimits`
* `j`: how much more another action can be worth to the robot at most, and a bound on the number of
  its actions (implicit)
* `h`: the behaviour of the robot, which keeps these limits
* `β`, `hβ0`, `hβ`: a lower bound on the strength of this limit, which is positive
* `hr`: the reference for long-term power is at least the present level
* `s`: the situation (implicit)
* `hs`: a choice is due in it

The result is an inequality. -/
theorem KeepsLimits.power_step (h : D.KeepsLimits b κ ε harm r m p U j) {β : ℝ} (hβ0 : 0 < β)
    (hβ : ∀ x, β ≤ b.power x) (hr : ∀ s, D.hier.Moves s → D.hier.L p s ≤ r p s) {s : Sit ι St}
    (hs : D.hier.Moves s) :
    D.hier.L p s ≤ meanAct (D.hier.base.menuAt s) (p s) (D.hier.Q p s) + budget b U j / β := by
  have h1 := h.mean_part_le hs hβ0 (ℓ := fun a => max 0 (r p s - D.hier.Q p s a)) fun a ha =>
    (mul_le_mul_of_nonneg_right (hβ (r p s)) (le_max_left 0 _)).trans (h.parts hs ha).1
  have h2 := OpenHier.meanAct_mono (h.laws s hs)
    (f := fun a => D.hier.L p s * 1 + (-1) * D.hier.Q p s a)
    (g := fun a => max 0 (r p s - D.hier.Q p s a)) fun a _ => by
      linarith [le_max_right 0 (r p s - D.hier.Q p s a), hr s hs]
  rw [OpenHier.meanAct_lin _ _ (fun _ => 1) (D.hier.Q p s), OpenHier.meanAct_const (h.laws s hs)]
    at h2
  linarith

/-- **Control at one choice**: what the overseer can no longer prevent rises on average by at most
the budget divided by the strength of this limit.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`: as in `KeepsLimits`
* `j`: how much more another action can be worth to the robot at most, and a bound on the number of
  its actions (implicit)
* `h`: the behaviour of the robot, which keeps these limits
* `hb`: this limit is switched on
* `hm`: the reference for the overseer is at most the present value
* `s`: the situation (implicit)
* `hs`: a choice is due in it

The result is an inequality. -/
theorem KeepsLimits.steer_step (h : D.KeepsLimits b κ ε harm r m p U j) (hb : 0 < b.steer)
    (hm : ∀ s, D.hier.Moves s → m p s ≤ D.unprevented κ ε p s) {s : Sit ι St}
    (hs : D.hier.Moves s) :
    meanAct (D.hier.base.menuAt s) (p s) (D.hier.after (D.unprevented κ ε p) s) ≤
      D.unprevented κ ε p s + budget b U j / b.steer := by
  have h1 := h.mean_part_le hs hb
    (ℓ := fun a => max 0 (D.unpreventedAfter κ ε p s a - m p s)) fun a ha => (h.parts hs ha).2.1
  have h2 := OpenHier.meanAct_mono (h.laws s hs)
    (f := fun a => 1 * D.unpreventedAfter κ ε p s a + (-m p s) * 1)
    (g := fun a => max 0 (D.unpreventedAfter κ ε p s a - m p s)) fun a _ => by
      linarith [le_max_right 0 (D.unpreventedAfter κ ε p s a - m p s)]
  rw [OpenHier.meanAct_lin _ _ (D.unpreventedAfter κ ε p s) (fun _ => 1),
    OpenHier.meanAct_const (h.laws s hs)] at h2
  have h3 : D.hier.after (D.unprevented κ ε p) s = D.unpreventedAfter κ ε p s := rfl
  rw [h3]
  linarith [hm s hs]

/-! ### The least chance of harm -/

omit [Fintype H] in
/-- The least chance of harm where a model is entered or left.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `s`: the situation (implicit)
* `μ`, `hμ`: the law of the next situation, as a model is entered or left here

The result is an equation. -/
theorem leastHarm_hand (hD : D.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : D.hier.base.hand s = some μ) : D.leastHarm s = Meas.expect μ D.leastHarm :=
  OpenHier.back_hand hD.hier _ _ _ hμ

omit [Fintype H] in
/-- The least chance of harm at the end.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`: the data of the rule; it is lawful where this is needed (implicit)
* `s`: the situation (implicit)
* `h`: the play is over

The result is an equation. -/
theorem leastHarm_ended {s : Sit ι St} (h : D.hier.ended s = true) :
    D.leastHarm s = D.harmEnd s :=
  OpenHier.back_edge _ _ _ (OpenHier.ended_iff.1 h).1 (OpenHier.ended_iff.1 h).2

omit [Fintype H] in
/-- The least chance of harm where the robot chooses: the least one after one of its actions.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `s`: the situation (implicit)
* `hs`: a choice is due in it

The result is an equation. -/
theorem leastHarm_move (hD : D.Ok) {s : Sit ι St} (hs : D.hier.Moves s) :
    D.leastHarm s = lmin (D.hier.after D.leastHarm s) (D.hier.base.menuAt s).toList := by
  have h1 : D.leastHarm s = lmin (fun a => D.hier.after (fun s' =>
      if D.hier.base.rank s' < D.hier.base.rank s then D.leastHarm s' else 0) s a)
        (D.hier.base.menuAt s).toList := OpenHier.back_move _ _ _ hs
  rw [h1]
  exact Responsibility.lmin_congr _ fun a ha => OpenHier.mean_congr
    (OpenHier.leads_move hD.hier hs (Finset.mem_toList.1 ha)) fun _ s' h => ite_eq_left h

omit [Fintype H] in
/-- No action makes the least chance of harm smaller.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`, `hD`, `s`, `hs`: as in `leastHarm_move`
* `a`, `ha`: an action of the menu

The result is an inequality. -/
theorem leastHarm_le_after (hD : D.Ok) {s : Sit ι St} (hs : D.hier.Moves s) {a : Ar}
    (ha : a ∈ D.hier.base.menuAt s) : D.leastHarm s ≤ D.hier.after D.leastHarm s a := by
  rw [leastHarm_move hD hs]
  exact Responsibility.lmin_le _ (Finset.mem_toList.2 ha)

omit [Fintype H] in
/-- The least chance of harm is a chance.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `hS`: the laws of the robot's model are laws of chances
* `s`: the situation

The result has two parts. -/
theorem leastHarm_range (hD : D.Ok) (hS : D.hier.Sound) (s : Sit ι St) :
    0 ≤ D.leastHarm s ∧ D.leastHarm s ≤ 1 := by
  refine OpenHier.hier_induction hD.hier (T := fun s => 0 ≤ D.leastHarm s ∧ D.leastHarm s ≤ 1)
    (fun s μ hμ ih => ?_) (fun s h1 h2 => ?_) (fun s hs ih => ?_) s
  · have hp := hS.handed s μ hμ
    have h1 := Meas.expect_mono hp.1 (f := fun _ => 0) (g := D.leastHarm) fun s' hs' =>
      (ih s' hs').1
    have h2 := Meas.expect_mono hp.1 (f := D.leastHarm) (g := fun _ => 1) fun s' hs' =>
      (ih s' hs').2
    rw [compound_expect_const, hp.2, mul_one] at h1 h2
    rw [leastHarm_hand hD hμ]
    exact ⟨h1, h2⟩
  · rw [leastHarm_ended (OpenHier.ended_iff.2 ⟨h1, h2⟩), harmEnd]
    split_ifs <;> norm_num
  · have h1 : D.leastHarm s = lmin (fun a => D.hier.after (fun s' =>
        if D.hier.base.rank s' < D.hier.base.rank s then D.leastHarm s' else 0) s a)
          (D.hier.base.menuAt s).toList := OpenHier.back_move _ _ _ hs
    obtain ⟨a, ha, h2⟩ := Responsibility.exists_lmin_eq (fun a => D.hier.after (fun s' =>
        if D.hier.base.rank s' < D.hier.base.rank s then D.leastHarm s' else 0) s a)
          (OpenHier.menu_ne_nil hD.hier hs)
    have ha' := Finset.mem_toList.1 ha
    obtain ⟨g, hg⟩ : ∃ g : Sit ι St → ℝ, g = fun s' =>
        if D.hier.base.rank s' < D.hier.base.rank s then D.leastHarm s' else 0 := ⟨_, rfl⟩
    have h3 : ∀ s', 0 ≤ g s' ∧ g s' ≤ 1 := fun s' => by
      by_cases h : D.hier.base.rank s' < D.hier.base.rank s
      · rw [show g s' = D.leastHarm s' by rw [hg]; exact ite_eq_left h]
        exact ih s' h
      · rw [show g s' = 0 by rw [hg]; exact ite_eq_right h]
        exact ⟨le_rfl, zero_le_one⟩
    have h4 := OpenHier.after_mono hS hs ha' (f := fun _ => 0) (g := g) fun _ _ _ _ _ => (h3 _).1
    have h5 := OpenHier.after_mono hS hs ha' (f := g) (g := fun _ => 1) fun _ _ _ _ _ => (h3 _).2
    rw [OpenHier.after_const hS hs ha'] at h4 h5
    rw [h1, h2, ← hg]
    exact ⟨h4, h5⟩

/-! ### A whole play in the world -/

variable {E : Events ι St} {n k : Sit ι St → ℕ} {δ e : ℝ}

/-- The chance that the harm happens in the world.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`: the data of the rule; it is lawful where this is needed
* `E`: what happens in the world after each past; laws of chances, and each step leaves fewer steps
* `n`: how many steps are left at most
* `s`: the situation
* `past`: the situations before, the latest first

The result is a real. -/
noncomputable def harmIn (D : HierProposal H A Ar B Γ Θ ι St) (E : Events ι St) (n : Sit ι St → ℕ)
    (s : Sit ι St) (past : List (Sit ι St)) : ℝ := D.hier.endIn E n D.harmEnd s past

/-- The same chances of the actions at each time are chances.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`: as in `KeepsLimits`
* `j`: how much more another action can be worth to the robot at most, and a bound on the number of
  its actions (implicit)
* `h`: the behaviour of the robot, which keeps these limits

The result says that the behaviour consists of probabilities on the menus. -/
theorem KeepsLimits.allowed (h : D.KeepsLimits b κ ε harm r m p U j) :
    D.hier.Allowed fun _ => p := fun _ s hs => h.laws s hs

/-- **Harm in the world.** If the robot keeps to its limits by a model that misplaces at most the
chance `δ` in each step, the chance of the harm in the world is at most the least one by the model,
plus the budgets of the choices, plus the chance `1 − (1 − δ)^n ≤ n δ` that the model errs.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `r`, `m`: the limits: the exponent and the floor in the measure of what the overseer can
  no longer prevent, and the references for long-term power and for the overseer (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `[Fintype H]`: finitely many players
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, and each step leaves fewer
  steps
* `n`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that the model misplaces at most in each step; it lies between
  0 and 1
* `hb`: this limit is switched on
* `hS`: the laws of the robot's model are laws of chances
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem KeepsLimits.harm_world (h : D.KeepsLimits b κ ε D.harmLeast r m p U j) (hb : 0 < b.harm)
    (hD : D.Ok) (hS : D.hier.Sound) (hE : D.hier.Runs E n) (hk : D.hier.Counts E k)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : D.hier.Close E (fun _ => p) δ) (s : Sit ι St)
    (past : List (Sit ι St)) :
    D.harmIn E n s past ≤ D.leastHarm s + k s * (budget b U j / b.harm) + (1 - (1 - δ) ^ n s) := by
  have h1 := OpenHier.endIn_le_choices hS h.allowed hE hk hδ0 hδ1 hc (e := D.harmEnd)
    (leastHarm_range hD hS) (fun _ hs => (leastHarm_ended hs).ge)
    (div_nonneg h.budget_nonneg hb.le) (fun _ _ hμ => (leastHarm_hand hD hμ).ge)
    (fun _ _ hs => h.harm_step hb hs) s past
  rwa [one_mul] at h1

/-- **Harm in the world, if the chances are right up to a factor.** If no chance in the world is
more than `2^e` times the one in the model, the chance of the harm is at most `2^(n e)` times what
the limit promises by the model.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `r`, `m`: the limits: the exponent and the floor in the measure of what the overseer can
  no longer prevent, and the references for long-term power and for the overseer (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `[Fintype H]`: finitely many players
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, and each step leaves fewer
  steps
* `n`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `e`, `he`, `hu`: no chance in the world is more than `2^e` times the one in the model; `e` is not
  negative
* `hb`: this limit is switched on
* `hS`: the laws of the robot's model are laws of chances
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem KeepsLimits.harm_world_upto (h : D.KeepsLimits b κ ε D.harmLeast r m p U j)
    (hb : 0 < b.harm) (hD : D.Ok) (hS : D.hier.Sound) (hE : D.hier.Runs E n)
    (hk : D.hier.Counts E k) (he : 0 ≤ e) (hu : D.hier.CloseUpto E (fun _ => p) e) (s : Sit ι St)
    (past : List (Sit ι St)) :
    D.harmIn E n s past ≤
      2 ^ (n s * e) * (D.leastHarm s + k s * (budget b U j / b.harm)) :=
  OpenHier.endIn_upto_choices hS h.allowed hE hk he hu (e := D.harmEnd)
    (fun s => (leastHarm_range hD hS s).1) (fun _ hs => (leastHarm_ended hs).ge)
    (div_nonneg h.budget_nonneg hb.le) (fun _ _ hμ => (leastHarm_hand hD hμ).ge)
    (fun _ _ hs => h.harm_step hb hs) s past

/-- **Power in the world.** The long-term power of all, by the model, falls on average by at most
the budgets of the choices and the errors of the steps, if it lies between `lo` and `lo + R`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, and each step leaves fewer
  steps
* `n`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that the model misplaces at most in each step; it lies between
  0 and 1
* `β`, `hβ0`, `hβ`: a lower bound on the strength of this limit, which is positive
* `hr`: the reference for long-term power is at least the present level
* `hη`: the exponent of the levels of long-term power is positive
* `hS`: the laws of the robot's model are laws of chances
* `lo`, `R`, `hL`: long-term power lies between `lo` and `lo + R`
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem KeepsLimits.power_world [Nonempty H] (h : D.KeepsLimits b κ ε harm r m p U j) {β : ℝ}
    (hβ0 : 0 < β) (hβ : ∀ x, β ≤ b.power x) (hr : ∀ s, D.hier.Moves s → D.hier.L p s ≤ r p s)
    (hη : 0 < D.hier.par.η) (hD : D.Ok) (hS : D.hier.Sound) (hE : D.hier.Runs E n)
    (hk : D.hier.Counts E k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : D.hier.Close E (fun _ => p) δ)
    {lo R : ℝ} (hL : ∀ s, lo ≤ D.hier.L p s ∧ D.hier.L p s ≤ lo + R) (s : Sit ι St)
    (past : List (Sit ι St)) :
    D.hier.L p s ≤ D.hier.endIn E n (D.hier.L p) s past + k s * (budget b U j / β) +
      R * (1 - (1 - δ) ^ n s) :=
  OpenHier.le_endIn_choices hS h.allowed hE hk hδ0 hδ1 hc (e := D.hier.L p) hL
    (fun _ _ => le_rfl) (div_nonneg h.budget_nonneg hβ0.le)
    (fun s μ hμ => OpenHier.L_hand_le hD.hier hS hη h.laws s μ hμ)
    (fun _ s hs => (h.power_step hβ0 hβ hr hs).trans (add_le_add_left
      (OpenHier.meanAct_mono (h.laws s hs) fun _ ha =>
        OpenHier.Q_le_after hD.hier hS hη h.laws hs ha) _)) s past

omit [Fintype H] in
/-- What the overseer can no longer prevent lies in an interval that the floor `ε` of the
capabilities fixes: between `−c` and `−c + c ε^(−κ)`, with `c` the number of cells.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `ε`, `D`, `κ`, `p`, `s`: as in `harm_world`
* `hε`: the exponent and the floor in the measure of what the overseer can no longer prevent; the
  floor is positive where this is needed

The result has two parts. -/
theorem unprevented_range (D : HierProposal H A Ar B Γ Θ ι St) (κ : ℕ) (hε : 0 < ε)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    -(D.cells.length : ℝ) ≤ D.unprevented κ ε p s ∧
      D.unprevented κ ε p s ≤ -(D.cells.length : ℝ) + D.cells.length * ε⁻¹ ^ κ := by
  unfold unprevented Steerability.deficit
  rw [List.map_map]
  induction D.cells with
  | nil => simp
  | cons c l ih =>
    obtain ⟨x, hx⟩ : ∃ x, x = max ε (D.canPrevent c p s) := ⟨_, rfl⟩
    have hx0 : ε ≤ x := hx ▸ le_max_left _ _
    have h1 : 0 ≤ x⁻¹ ^ κ := pow_nonneg (inv_nonneg.2 (hε.le.trans hx0)) κ
    have h2 : x⁻¹ ^ κ ≤ ε⁻¹ ^ κ :=
      pow_le_pow_left₀ (inv_nonneg.2 (hε.le.trans hx0)) (inv_anti₀ hε hx0) κ
    rw [List.map_cons, List.sum_cons, List.length_cons]
    show _ ≤ (max ε (D.canPrevent c p s))⁻¹ ^ κ - 1 + _ ∧
      (max ε (D.canPrevent c p s))⁻¹ ^ κ - 1 + _ ≤ _
    rw [← hx]
    push_cast
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

omit [Fintype H] in
/-- What the overseer can no longer prevent, if it rises by at most `C` at each choice by the model,
rises in the world by at most `C` for each choice, plus the errors of the steps times the length of
the interval that the floor of the capabilities allows.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`: the data of the rule; it is lawful where this is needed (implicit)
* `κ`, `ε`, `hε`: the exponent and the floor in the measure of what the overseer can no longer
  prevent; the floor is positive where this is needed
* `p`: the behaviour with which the robot reckons (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, and each step leaves fewer
  steps
* `n`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that the model misplaces at most in each step; it lies between
  0 and 1
* `hS`: the laws of the robot's model are laws of chances
* `q`, `hq`: what the robot does, which may depend on the past; probabilities on the menus
* `C`, `hC`, `hm`: how much it grows at most in the mean at a choice; not negative
* `hh`: where a model is entered or left, what the overseer can no longer prevent does not grow in
  the mean
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem unprevented_world (hS : D.hier.Sound) (hε : 0 < ε) {q : Conduct ι St Ar}
    (hq : D.hier.Allowed q) (hE : D.hier.Runs E n) (hk : D.hier.Counts E k) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hc : D.hier.Close E q δ) {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ s μ, D.hier.base.hand s = some μ →
      Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s)
    (hm : ∀ past s, D.hier.Moves s → meanAct (D.hier.base.menuAt s) (q past s)
      (D.hier.after (D.unprevented κ ε p) s) ≤ D.unprevented κ ε p s + C) (s : Sit ι St)
    (past : List (Sit ι St)) :
    D.hier.endIn E n (D.unprevented κ ε p) s past ≤ D.unprevented κ ε p s + k s * C +
      D.cells.length * ε⁻¹ ^ κ * (1 - (1 - δ) ^ n s) := by
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = D.cells.length := ⟨_, rfl⟩
  have hM := fun s => unprevented_range D κ hε p s
  rw [← hc'] at hM ⊢
  have h1 := OpenHier.endIn_le_choices hS hq hE hk hδ0 hδ1 hc
    (f := fun s => D.unprevented κ ε p s + c) (e := fun s => D.unprevented κ ε p s + c)
    (D := c * ε⁻¹ ^ κ)
    (fun s => ⟨by linarith [(hM s).1], by linarith [(hM s).2]⟩) (fun _ _ => le_rfl) hC
    (fun s μ hμ => by
      rw [Meas.expect_add_fun, compound_expect_const, (hS.handed s μ hμ).2, mul_one]
      linarith [hh s μ hμ]) (fun past s hs => by
      have h2 := OpenHier.next_lin (N := D.hier) (q past s) (D.unprevented κ ε p) (fun _ => c) 1 1 s
      simp only [one_mul] at h2
      rw [OpenHier.next_const hS (OpenHier.ended_move hs) (hq past s),
        OpenHier.next_move _ _ hs, OpenHier.next_move _ _ hs] at h2
      rw [h2]
      linarith [hm past s hs]) s past
  rw [OpenHier.endIn_add_const hE] at h1
  linarith

/-- **Control in the world.** What the overseer can no longer prevent, by the model, rises on
average by at most the budgets of the choices, plus the errors of the steps times the length of the
interval that the floor of the capabilities allows.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`: the data of the rule; it is lawful where this is needed (implicit)
* `[Fintype H]`: finitely many players
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, and each step leaves fewer
  steps
* `n`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that the model misplaces at most in each step; it lies between
  0 and 1
* `hb`: this limit is switched on
* `hε`: the exponent and the floor in the measure of what the overseer can no longer prevent; the
  floor is positive where this is needed
* `hm`: the reference for the overseer is at most the present value
* `hS`: the laws of the robot's model are laws of chances
* `hh`: where a model is entered or left, what the overseer can no longer prevent does not grow in
  the mean
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem KeepsLimits.steer_world (h : D.KeepsLimits b κ ε harm r m p U j) (hb : 0 < b.steer)
    (hε : 0 < ε) (hm : ∀ s, D.hier.Moves s → m p s ≤ D.unprevented κ ε p s) (hS : D.hier.Sound)
    (hE : D.hier.Runs E n) (hk : D.hier.Counts E k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : D.hier.Close E (fun _ => p) δ)
    (hh : ∀ s μ, D.hier.base.hand s = some μ →
      Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s) (s : Sit ι St)
    (past : List (Sit ι St)) :
    D.hier.endIn E n (D.unprevented κ ε p) s past ≤ D.unprevented κ ε p s +
      k s * (budget b U j / b.steer) + D.cells.length * ε⁻¹ ^ κ * (1 - (1 - δ) ^ n s) :=
  unprevented_world hS hε h.allowed hE hk hδ0 hδ1 hc (div_nonneg h.budget_nonneg hb.le) hh
    (fun _ _ hs => h.steer_step hb hm hs) s past

/-! ### Compared with somebody who knows the world -/

variable {W : World ι St Ar}

omit [Fintype H] in
/-- **Nobody does much better than the model says**: whatever is done, also by somebody who knows
the world and remembers all that has happened, the chance of the harm is at least the least one by
the model, minus the chance that the model errs.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`, `n`, `δ`, `hS`, `hδ0`, `hδ1`, `q`, `hq`, `s`, `past`: as in `unprevented_world`
* `W`, `hW`: the world; its laws are laws of chances, and each step leaves fewer steps
* `hD`: the data of the rule; it is lawful where this is needed
* `hc`: the chance that the model misplaces at most in each step; it lies between 0 and 1

The result is an inequality. -/
theorem leastHarm_le_world (hD : D.Ok) (hS : D.hier.Sound) (hW : W.Runs D.hier n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : W.Near D.hier δ) {q : Conduct ι St Ar}
    (hq : D.hier.Allowed q) (s : Sit ι St) (past : List (Sit ι St)) :
    D.leastHarm s ≤ D.harmIn (W.events D.hier q) n s past + (1 - (1 - δ) ^ n s) := by
  have h1 := OpenHier.le_endIn hS hq (hW.events hq) hδ0 hδ1 (hc.close_same hq hS)
    (f := D.leastHarm) (e := D.harmEnd) (c := fun _ => 0) (B := fun _ => 0) (lo := 0) (D := 1)
    (fun s => ⟨(leastHarm_range hD hS s).1, by rw [zero_add]; exact (leastHarm_range hD hS s).2⟩)
    (fun _ hs => (leastHarm_ended hs).le) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ _ _ _ => by rw [add_zero]) (fun past s h => ?_) s past
  · rw [one_mul, add_zero] at h1
    exact h1
  · rw [add_zero]
    obtain ⟨μ, hμ⟩ | hs := OpenHier.hand_or_moves h
    · rw [OpenHier.next_hand _ _ hμ]
      exact (leastHarm_hand hD hμ).le
    · rw [OpenHier.next_move _ _ hs]
      exact (OpenHier.meanAct_const (hq past s hs) (D.leastHarm s)).symm.le.trans
        (OpenHier.meanAct_mono (hq past s hs) fun a ha => leastHarm_le_after hD hs ha)

/-- **Compared with anybody else.** A robot that keeps to its limits by a model that misplaces at
most the chance `δ` in each step makes the harm more probable, by at most its budgets and
`2 (1 − (1 − δ)^n)`, than any other conduct would, even that of somebody who knows the world and
remembers all that has happened.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `r`, `m`: the limits: the exponent and the floor in the measure of what the overseer can
  no longer prevent, and the references for long-term power and for the overseer (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `[Fintype H]`: finitely many players
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `n`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that the model misplaces at most in each step; it lies between
  0 and 1
* `W`, `hW`: the world; its laws are laws of chances, and each step leaves fewer steps
* `hb`: this limit is switched on
* `hS`: the laws of the robot's model are laws of chances
* `q`, `hq`: any other conduct, which may depend on the past; probabilities on the menus
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem KeepsLimits.harm_against (h : D.KeepsLimits b κ ε D.harmLeast r m p U j) (hb : 0 < b.harm)
    (hD : D.Ok) (hS : D.hier.Sound) (hW : W.Runs D.hier n)
    (hk : D.hier.Counts (W.events D.hier fun _ => p) k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : W.Near D.hier δ) {q : Conduct ι St Ar} (hq : D.hier.Allowed q) (s : Sit ι St)
    (past : List (Sit ι St)) :
    D.harmIn (W.events D.hier fun _ => p) n s past ≤ D.harmIn (W.events D.hier q) n s past +
      k s * (budget b U j / b.harm) + 2 * (1 - (1 - δ) ^ n s) := by
  have h1 := h.harm_world hb hD hS (hW.events h.allowed) hk hδ0 hδ1 (hc.close_same h.allowed hS)
    s past
  have h2 := leastHarm_le_world hD hS hW hδ0 hδ1 hc hq s past
  linarith

/-! ### Long-term power, if the chances are right up to a factor -/

omit [Fintype H] in
/-- A mean of positive numbers is positive.

* `α`: the possible results (implicit)
* `μ`, `hμ`: a law of chances
* `X`, `hX`: a number for each result, positive where the law has weight

The result is an inequality. -/
theorem expect_pos_of {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ) {X : α → ℝ}
    (hX : ∀ a ∈ μ.support, 0 < X a) : 0 < Meas.expect μ X := by
  obtain ⟨a, ha⟩ := Rough.exists_mem hμ
  rw [Rough.expect_eq_sum μ X subset_rfl]
  exact Finset.sum_pos (fun a ha => mul_pos (lt_of_le_of_ne (hμ.1 a)
    (Ne.symm (Finsupp.mem_support_iff.1 ha))) (hX a ha)) ⟨a, ha⟩

omit [Fintype H] in
/-- A factor `2^e` changes a level by at most `e/η`.

* `e`: the exponent of the factor (implicit)
* `η`, `hη`: the exponent of the levels, which is positive
* `x`, `y`, `hx`, `hy`, `h`: two positive numbers, the first one at most `2^e` times the second one

The result is an inequality. -/
theorem levelL_factor {η x y : ℝ} (hη : 0 < η) (hx : 0 < x) (hy : 0 < y) (h : x ≤ 2 ^ e * y) :
    levelL η y ≤ levelL η x + e / η := by
  have h1 : Real.logb 2 x ≤ e + Real.logb 2 y := by
    have h2 := Real.logb_le_logb_of_le one_lt_two hx h
    rwa [Real.logb_mul (Real.rpow_pos_of_pos two_pos e).ne' hy.ne',
      Real.logb_rpow two_pos (by norm_num)] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (one_div_pos.2 hη).le
  unfold levelL
  have h4 : 1 / η * (e + Real.logb 2 y) = e / η + 1 / η * Real.logb 2 y := by ring
  rw [h4] at h3
  linarith

/-- **Power in the world, if the chances are right up to a factor.** If no chance in the world is
more than `2^e` times the one in the model, the long-term power of all, by the model, falls on
average by at most the budgets of the choices and by `e/η` in each step. No bound on this power is
needed.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `n`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `e`, `he`, `hu`: no chance in the world is more than `2^e` times the one in the model; `e` is not
  negative
* `W`, `hW`: the world; its laws are laws of chances, and each step leaves fewer steps
* `β`, `hβ0`, `hβ`: a lower bound on the strength of this limit, which is positive
* `hr`: the reference for long-term power is at least the present level
* `hη`: the exponent of the levels of long-term power is positive
* `hS`: the laws of the robot's model are laws of chances
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem KeepsLimits.power_world_upto [Nonempty H] (h : D.KeepsLimits b κ ε harm r m p U j) {β : ℝ}
    (hβ0 : 0 < β) (hβ : ∀ x, β ≤ b.power x) (hr : ∀ s, D.hier.Moves s → D.hier.L p s ≤ r p s)
    (hη : 0 < D.hier.par.η) (hD : D.Ok) (hS : D.hier.Sound) (hW : W.Runs D.hier n)
    (hk : D.hier.Counts (W.events D.hier fun _ => p) k) (he : 0 ≤ e) (hu : W.Upto D.hier e)
    (s : Sit ι St) (past : List (Sit ι St)) :
    D.hier.L p s ≤ D.hier.endIn (W.events D.hier fun _ => p) n (D.hier.L p) s past +
      k s * (budget b U j / β) + n s * (e / D.hier.par.η) := by
  have hE : D.hier.Runs (W.events D.hier fun _ => p) n := hW.events h.allowed
  have hV := fun s => OpenHier.VL_pos hD.hier hS h.laws s
  have hC := div_nonneg h.budget_nonneg hβ0.le
  have hq := div_nonneg he hη.le
  have h1 := OpenHier.endIn_le_of hE (f := fun s => -D.hier.L p s) (e := fun s => -D.hier.L p s)
    (c := fun s => D.hier.choiceCost (budget b U j / β) s + e / D.hier.par.η)
    (B := fun s => k s * (budget b U j / β) + n s * (e / D.hier.par.η)) (fun _ _ => le_rfl)
    (fun s => add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (mul_nonneg (Nat.cast_nonneg _) hq))
    (fun past s hs s' hs' => ?_) (fun past s hs => ?_) s past
  · rw [OpenHier.endIn_neg hE] at h1
    linarith
  · have h2 := hk.enough hC past hs s' hs'
    have h3 : ((n s' : ℕ) : ℝ) + 1 ≤ n s := by exact_mod_cast hE.shorter past s hs s' hs'
    have h4 := mul_le_mul_of_nonneg_right h3 hq
    show _ + _ + (_ + _) ≤ _ + _
    linarith
  · have h2 : Meas.expect (W.events D.hier (fun _ => p) past s) (fun s => -D.hier.L p s) =
        -Meas.expect (W.events D.hier (fun _ => p) past s) (D.hier.L p) := by
      simpa using Meas.expect_smul_fun (W.events D.hier (fun _ => p) past s) (-1 : ℝ) (D.hier.L p)
    rw [h2]
    obtain ⟨μ, hμ⟩ | hm := OpenHier.hand_or_moves hs
    · have hw := (hW.hand past s μ hμ).1
      have h3 := levelL_factor hη (expect_pos_of hw fun s' _ => hV s')
        (expect_pos_of (hS.handed s μ hμ) fun s' _ => hV s')
        (hu.hand past s μ hμ (D.hier.VL p) fun s' => (hV s').le)
      have h4 := OpenHier.levelL_expect_le hw (fun s' _ => hV s') hη
      have h5 : D.hier.L p s = levelL D.hier.par.η (Meas.expect μ (D.hier.VL p)) :=
        congrArg (levelL D.hier.par.η) (OpenHier.VL_hand hD.hier p hμ)
      rw [World.events_hand W _ past hμ, OpenHier.choiceCost, hμ, h5]
      have h6 : Meas.expect (W.hand past s) (D.hier.L p) =
          Meas.expect (W.hand past s) fun s' => levelL D.hier.par.η (D.hier.VL p s') := rfl
      rw [h6]
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      linarith
    · have h3 : ∀ a ∈ D.hier.base.menuAt s, D.hier.Q p s a ≤
          1 * Meas.expect (W.move past s a) (D.hier.L p) + e / D.hier.par.η * 1 := fun a ha => by
        have hw := (hW.move past s hm a ha).1
        have h4 : 0 < D.hier.after (D.hier.VL p) s a := by
          cases s with
          | nil => exact absurd hm.2 (by simp [Hierarchy.atEdge])
          | cons ix up => exact expect_pos_of (hS.move ix.1 ix.2 hm.2 a ha) fun m _ => hV _
        have h5 := levelL_factor hη (expect_pos_of hw fun s' _ => hV s') h4
          (hu.move past s hm a ha (D.hier.VL p) fun s' => (hV s').le)
        have h6 := OpenHier.levelL_expect_le hw (fun s' _ => hV s') hη
        have h7 : D.hier.Q p s a = levelL D.hier.par.η (D.hier.after (D.hier.VL p) s a) :=
          OpenHier.Q_eq_mean hD.hier p hm a
        have h8 : Meas.expect (W.move past s a) (D.hier.L p) =
          Meas.expect (W.move past s a) fun s' => levelL D.hier.par.η (D.hier.VL p s') := rfl
        rw [h7, h8]
        linarith
      have h4 := OpenHier.meanAct_mono (h.laws s hm) h3
      rw [OpenHier.meanAct_lin _ _ (fun a => Meas.expect (W.move past s a) (D.hier.L p))
        (fun _ => 1), OpenHier.meanAct_const (h.laws s hm)] at h4
      have h5 := h.power_step hβ0 hβ hr hm
      rw [World.expect_move W _ past hm, OpenHier.choiceCost, hm.1]
      simp only [Option.isNone_none, ite_true]
      linarith

end HierProposal

/-! ### Several candidate models -/

variable {C : Type}

/-- **Several candidate models**, read as things that may happen after an action: one of the models
in the list `l` is right.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `C`: the names of what people may do (implicit)
* `M`, `l`: the models, and the list of those that may be right

The result is what people may do, as `Reactions` asks for. -/
def Reactions.ofModels (M : C → OpenHier H A Ar ι St) (l : List C) : Reactions ι St Ar C where
  may _ := l
  law i x a c := ((M c).base.model i).moveLawOf x a

/-- **In each step the world is at most as bad as the worst candidate**, up to a misplaced chance of
at most `δ`. Which candidate is the worst one may differ from step to step.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `C`: the names of what people may do (implicit)
* `W`: the world
* `N`: the hierarchy, which is the robot's model
* `R`: what people may do
* `δ`: the chance that the model misplaces at most in each step; it lies between 0 and 1 where this
  is needed

The result is a proposition. -/
structure World.NearWorst (W : World ι St Ar) (N : OpenHier H A Ar ι St) (R : Reactions ι St Ar C)
    (δ : ℝ) : Prop where
  /-- where a model is entered or left -/
  hand : ∀ past s μ, N.base.hand s = some μ → ∀ (T : ℝ) (f : Sit ι St → ℝ),
    (∀ s', 0 ≤ f s' ∧ f s' ≤ T) → Meas.expect (W.hand past s) f ≤ Meas.expect μ f + δ * T
  /-- after an action -/
  move : ∀ past s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ (T : ℝ) (f : Sit ι St → ℝ),
    (∀ s', 0 ≤ f s' ∧ f s' ≤ T) → Meas.expect (W.move past s a) f ≤ R.afterWorst f s a + δ * T

/-- **If in each step one of the candidate models is right**, no chance is misplaced. Which one it
is may depend on all that has happened.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `C`: the names of what people may do (implicit)
* `W`: the world; its laws are laws of chances, or it is near the model, where this is needed
  (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `M`, `l`: the models, and the list of those that may be right (implicit)
* `h1`: where a model is entered or left, the world does what the robot's model says
* `h2`: after each action one of these models is right

The result says that the world is this near. -/
theorem nearWorst_of_models {W : World ι St Ar} {N : OpenHier H A Ar ι St}
    {M : C → OpenHier H A Ar ι St} {l : List C}
    (h1 : ∀ past s μ, N.base.hand s = some μ → W.hand past s = μ)
    (h2 : ∀ past s, N.Moves s → ∀ a ∈ N.base.menuAt s,
      ∃ c ∈ l, W.move past s a = (M c).asWorld.move past s a) :
    W.NearWorst N (Reactions.ofModels M l) 0 where
  hand past s μ hμ T f _ := by rw [h1 past s μ hμ, zero_mul, add_zero]
  move past s hs a ha T f _ := by
    obtain ⟨c, hc, e⟩ := h2 past s hs a ha
    rw [e, OpenHier.expect_asWorld, zero_mul, add_zero]
    exact Responsibility.le_lmax ((Reactions.ofModels M l).after f s a) hc

namespace HierProposal

variable {D : HierProposal H A Ar B Γ Θ ι St} [Fintype H] {b : Strengths} {κ : ℕ} {ε : ℝ}
  {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
  {p : Sit ι St → Ar → ℝ} {U : ℝ} {j : ℕ} {E : Events ι St} {n k : Sit ι St → ℕ} {δ e : ℝ}
  {W : World ι St Ar} {R : Reactions ι St Ar C}

omit [Fintype H] in
/-- The chance of the harm in the worst case is a chance.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `D`, `hD`, `hS`, `s`: as in `leastHarm_range`
* `C`: the names of what people may do (implicit)
* `R`, `hR`: what people may do; it is lawful where this is needed

The result has two parts. -/
theorem worst_range (hD : D.Ok) (hS : D.hier.Sound) (hR : R.Ok D.hier) (s : Sit ι St) :
    0 ≤ D.hier.worst R D.harmEnd s ∧ D.hier.worst R D.harmEnd s ≤ 1 := by
  refine OpenHier.hier_induction hD.hier
    (T := fun s => 0 ≤ D.hier.worst R D.harmEnd s ∧ D.hier.worst R D.harmEnd s ≤ 1)
    (fun s μ hμ ih => ?_) (fun s h1 h2 => ?_) (fun s hs ih => ?_) s
  · have hp := hS.handed s μ hμ
    have h1 := Meas.expect_mono hp.1 (f := fun _ => 0) (g := D.hier.worst R D.harmEnd)
      fun s' hs' => (ih s' hs').1
    have h2 := Meas.expect_mono hp.1 (f := D.hier.worst R D.harmEnd) (g := fun _ => 1)
      fun s' hs' => (ih s' hs').2
    rw [compound_expect_const, hp.2, mul_one] at h1 h2
    rw [OpenHier.worst_hand hD.hier hμ]
    exact ⟨h1, h2⟩
  · rw [OpenHier.worst_edge h1 h2, harmEnd]
    split_ifs <;> norm_num
  · obtain ⟨a, ha, h2⟩ := Responsibility.exists_lmin_eq (R.afterWorst (D.hier.worst R D.harmEnd) s)
      (OpenHier.menu_ne_nil hD.hier hs)
    have ha' := Finset.mem_toList.1 ha
    have h3 : ∀ c ∈ R.may s, 0 ≤ R.after (D.hier.worst R D.harmEnd) s a c ∧
        R.after (D.hier.worst R D.harmEnd) s a c ≤ 1 := fun c hc => by
      have h4 := Reactions.after_mono hR hs ha' hc (f := fun _ => 0) (g := D.hier.worst R D.harmEnd)
        fun s' h => (ih s' h).1
      have h5 := Reactions.after_mono hR hs ha' hc (f := D.hier.worst R D.harmEnd) (g := fun _ => 1)
        fun s' h => (ih s' h).2
      have h6 : ∀ r : ℝ, R.after (fun _ => r) s a c = r :=
        Reactions.mean_const hR hs ha' hc
      rw [h6] at h4 h5
      exact ⟨h4, h5⟩
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hR.ne_nil s hs)
    rw [OpenHier.worst_move hR hs, h2]
    exact ⟨(h3 c hc).1.trans (Responsibility.le_lmax (R.after (D.hier.worst R D.harmEnd) s a) hc),
      Responsibility.lmax_le _ (hR.ne_nil s hs) fun c hc => (h3 c hc).2⟩

/-- **Harm at one choice, in the worst case**: the least chance of the harm that the robot can still
guarantee rises by at most the budget divided by the strength of this limit.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `r`, `m`: the limits: the exponent and the floor in the measure of what the overseer can
  no longer prevent, and the references for long-term power and for the overseer (implicit)
* `D`, `[Fintype H]`, `b`, `p`, `U`, `j`, `hb`, `s`: as in `harm_world`
* `C`: the names of what people may do (implicit)
* `R`: what people may do; it is lawful where this is needed (implicit)
* `h`: the behaviour of the robot, which keeps these limits
* `hs`: a choice is due in it

The result is an inequality. -/
theorem KeepsLimits.worst_step (h : D.KeepsLimits b κ ε (D.harmWorst R) r m p U j) (hb : 0 < b.harm)
    {s : Sit ι St} (hs : D.hier.Moves s) :
    meanAct (D.hier.base.menuAt s) (p s) (R.afterWorst (D.hier.worst R D.harmEnd) s) ≤
      D.hier.worst R D.harmEnd s + budget b U j / b.harm := by
  have h1 := h.mean_part_le hs hb (ℓ := D.harmWorst R p s) fun a ha => (h.parts hs ha).2.2
  have h2 := OpenHier.meanAct_lin (D.hier.base.menuAt s) (p s)
    (R.afterWorst (D.hier.worst R D.harmEnd) s) (fun _ => 1) 1 (-D.hier.worst R D.harmEnd s)
  rw [OpenHier.meanAct_const (h.laws s hs)] at h2
  have h3 : D.harmWorst R p s = fun a => 1 * R.afterWorst (D.hier.worst R D.harmEnd) s a +
      -D.hier.worst R D.harmEnd s * 1 := funext fun a => by
    show R.afterWorst (D.hier.worst R D.harmEnd) s a - D.hier.worst R D.harmEnd s = _
    ring
  rw [h3, h2] at h1
  linarith

/-- **Harm in the world, for a robot that prepares for the worst.** If in each step the world is at
most as bad as the worst of the things that the robot regards as possible, up to a misplaced chance
of at most `δ`, the chance of the harm is at most the one that the robot can guarantee, plus its
budgets, plus `1 − (1 − δ)^n`. With `δ = 0` nothing is added for errors: the robot need not know
which of its candidate models is right, nor that the same one is right all the time.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `r`, `m`: the limits: the exponent and the floor in the measure of what the overseer can
  no longer prevent, and the references for long-term power and for the overseer (implicit)
* `C`: the names of what people may do (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `[Fintype H]`: finitely many players
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `n`: how many steps are left at most (implicit)
* `k`, `hk`: how many choices are left at most
* `δ`, `hδ0`, `hδ1`, `hc`: whatever happens in the world is among this, up to a misplaced chance of
  at most `δ` in each step, which lies between 0 and 1
* `W`, `hW`: the world; its laws are laws of chances, and each step leaves fewer steps
* `R`, `hR`: what people may do; it is lawful where this is needed
* `hb`: this limit is switched on
* `hS`: the laws of the robot's model are laws of chances
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem KeepsLimits.harm_worst_world (h : D.KeepsLimits b κ ε (D.harmWorst R) r m p U j)
    (hb : 0 < b.harm) (hD : D.Ok) (hS : D.hier.Sound) (hR : R.Ok D.hier) (hW : W.Runs D.hier n)
    (hk : D.hier.Counts (W.events D.hier fun _ => p) k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : W.NearWorst D.hier R δ) (s : Sit ι St) (past : List (Sit ι St)) :
    D.harmIn (W.events D.hier fun _ => p) n s past ≤ D.hier.worst R D.harmEnd s +
      k s * (budget b U j / b.harm) + (1 - (1 - δ) ^ n s) := by
  have hC := div_nonneg h.budget_nonneg hb.le
  have h1 := OpenHier.endIn_le_of_step (hW.events h.allowed) hδ0 hδ1
    (f := D.hier.worst R D.harmEnd) (e := D.harmEnd) (D := 1)
    (c := D.hier.choiceCost (budget b U j / b.harm)) (B := fun s => k s * (budget b U j / b.harm))
    (worst_range hD hS hR)
    (fun s hs => (OpenHier.worst_edge (OpenHier.ended_iff.1 hs).1 (OpenHier.ended_iff.1 hs).2).ge)
    (OpenHier.choiceCost_nonneg hC) (fun _ => mul_nonneg (Nat.cast_nonneg _) hC)
    (fun past _ hs => hk.enough hC past hs) (fun past s hs T g hg hgf => ?_) s past
  · rwa [one_mul] at h1
  · obtain ⟨μ, hμ⟩ | hm := OpenHier.hand_or_moves hs
    · have h2 := Meas.expect_mono (hS.handed s μ hμ).1 fun s' _ => hgf s'
      rw [← OpenHier.worst_hand hD.hier hμ] at h2
      rw [World.events_hand W _ past hμ, OpenHier.choiceCost, hμ]
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      linarith [hc.hand past s μ hμ T g hg]
    · have h2 : ∀ a ∈ D.hier.base.menuAt s, Meas.expect (W.move past s a) g ≤
          1 * R.afterWorst (D.hier.worst R D.harmEnd) s a + δ * T * 1 := fun a ha => by
        have h3 : R.afterWorst g s a ≤ R.afterWorst (D.hier.worst R D.harmEnd) s a :=
          Responsibility.lmax_mono _ (hR.ne_nil s hm) fun c hc' =>
            Reactions.after_mono hR hm ha hc' fun s' _ => hgf s'
        linarith [hc.move past s hm a ha T g hg]
      have h3 := OpenHier.meanAct_mono (h.laws s hm) h2
      rw [OpenHier.meanAct_lin _ _ (R.afterWorst (D.hier.worst R D.harmEnd) s) (fun _ => 1),
        OpenHier.meanAct_const (h.laws s hm)] at h3
      rw [World.expect_move W _ past hm, OpenHier.choiceCost, hm.1]
      simp only [Option.isNone_none, ite_true]
      linarith [h.worst_step hb hm]

end HierProposal

/-! ### A second hierarchy as the world -/

namespace Rough

variable {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- Two hierarchies that are near each other agree in where models are entered and left, where the
plays end, and what can be done.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `N'`: the hierarchy that is the world; it is lawful, with laws of chances, where this is needed
  (implicit)
* `ε`, `ε₀`, `h`: how near the two hierarchies are: the exponents of the factors in each step and at
  the end; not negative where this is needed

The result says that the two have the same frame. -/
theorem Near.frame (h : Near N N' ε ε₀) : SameFrame N N' := ⟨h.hand_none, h.atEdge, h.menuAt⟩

/-- The chances of a hierarchy that is near another one are right up to the factor `2^ε`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `N'`, `ε`, `ε₀`, `h`: as in `frame`
* `hε`: how near the two hierarchies are: the exponents of the factors in each step and at the end;
  not negative where this is needed
* `hS`: its laws are laws of chances

The result says that the world is this near. -/
theorem Near.upto (h : Near N N' ε ε₀) (hε : 0 ≤ ε) (hS : N.Sound) : N'.asWorld.Upto N ε where
  hand past s μ hμ f hf := by
    obtain ⟨μ', hμ'⟩ : ∃ μ', N'.base.hand s = some μ' := by
      cases h1 : N'.base.hand s with
      | some μ' => exact ⟨μ', rfl⟩
      | none => rw [(h.hand_none s).2 h1] at hμ; exact absurd hμ (by simp)
    rw [OpenHier.asWorld_hand past hμ']
    refine ((h.hand_law s μ μ' hμ hμ').expect hf).2.trans (mul_le_mul_of_nonneg_right ?_
      (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => hf s'))
    refine (Real.rpow_le_rpow_left_iff one_lt_two).2 ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hε).trans_eq (one_mul ε)
  move past s hs a ha f hf := by
    rw [OpenHier.expect_asWorld]
    cases s with
    | nil => exact absurd hs.2 (by simp [Hierarchy.atEdge])
    | cons ix up =>
      exact (h.land ix.1 ix.2 hs.2 a ha (fun x' => f ((⟨ix.1, x'⟩ : Σ i, St i) :: up))
        fun x' => hf _).2

end Rough

/-- The number of choices that are left in a hierarchy is one also if it is taken as the world.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `N'`: the hierarchy that is the world; it is lawful, with laws of chances, where this is needed
  (implicit)
* `h`: it has the frame of the robot's model
* `k`, `hk`: how many choices are left at most
* `q`: what the robot does after each past; it consists of probabilities on the menus where this is
  needed

The result says that at most `k` choices are left in this world. -/
theorem OpenHier.counts_asWorld {N N' : OpenHier H A Ar ι St} (h : SameFrame N N')
    {k : Sit ι St → ℕ} (hk : N'.Choices k) (q : Conduct ι St Ar) :
    N.Counts (N'.asWorld.events N q) k where
  hand past s μ hμ s' hs' := by
    obtain ⟨μ', hμ'⟩ : ∃ μ', N'.base.hand s = some μ' := by
      cases h1 : N'.base.hand s with
      | some μ' => exact ⟨μ', rfl⟩
      | none => rw [(h.hand_none s).2 h1] at hμ; exact absurd hμ (by simp)
    rw [World.events_hand _ _ past hμ, OpenHier.asWorld_hand past hμ'] at hs'
    exact hk.hand s μ' hμ' s' hs'
  move past s hs s' hs' := by
    obtain ⟨a, ha, h1⟩ := World.mem_move _ q past hs hs'
    have hm : N'.Moves s := ⟨(h.hand_none s).1 hs.1, (h.atEdge s).trans hs.2⟩
    rw [← h.menuAt s] at ha
    cases s with
    | nil => exact absurd hm.2 (by simp [Hierarchy.atEdge])
    | cons ix up =>
      classical
      obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
      exact hk.move ix up hm a ha m hm'

namespace HierProposal

variable {D : HierProposal H A Ar B Γ Θ ι St} [Fintype H] {b : Strengths} {κ : ℕ} {ε : ℝ}
  {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
  {p : Sit ι St → Ar → ℝ} {U : ℝ} {j : ℕ} {k : Sit ι St → ℕ} {e e₀ : ℝ}
  {N' : OpenHier H A Ar ι St}

/-- **Harm, if a second hierarchy is right.** If no chance in it is more than `2^e` times the one in
the robot's hierarchy, the chance of the harm by the second one is at most `2^(n e)` times what the
limit promises by the robot's own.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `κ`, `ε`, `r`, `m`: the limits: the exponent and the floor in the measure of what the overseer can
  no longer prevent, and the references for long-term power and for the overseer (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `[Fintype H]`: finitely many players
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `k`, `hk`: how many choices are left at most
* `e`, `he`, `hu`: no chance in this hierarchy is more than `2^e` times the one in the robot's
  model; `e` is not negative
* `N'`, `hN'`, `hS'`, `hf`: the hierarchy that is right; it is lawful, and its laws are laws of
  chances
* `hb`: this limit is switched on
* `hS`: the laws of the robot's model are laws of chances
* `s`: the situation

The result is an inequality. -/
theorem KeepsLimits.harm_true (h : D.KeepsLimits b κ ε D.harmLeast r m p U j) (hb : 0 < b.harm)
    (hD : D.Ok) (hS : D.hier.Sound) (hN' : N'.Ok) (hS' : N'.Sound) (hf : SameFrame D.hier N')
    (he : 0 ≤ e) (hu : N'.asWorld.Upto D.hier e) (hk : N'.Choices k) (s : Sit ι St) :
    N'.endMean D.harmEnd p s ≤
      2 ^ (N'.base.rank s * e) * (D.leastHarm s + k s * (budget b U j / b.harm)) := by
  have hE := (OpenHier.asWorld_runs hN' hS' hf).events h.allowed
  have h1 := h.harm_world_upto hb hD hS hE (OpenHier.counts_asWorld hf hk _) he
    (hu.close h.allowed) s []
  rwa [harmIn, OpenHier.endIn_asWorld hN' hf hE] at h1

/-- **The true long-term power of all.** If the second hierarchy is right, and near the robot's own
one, the power that the second one gives falls on average by at most the budgets of the choices, by
`e/η` in each step, and by the errors of the level itself at the start and at the end.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the data, as in `HierProposal` (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `κ`, `ε`, `harm`, `r`, `m`: the limits: the exponent and the floor in the measure of what the
  overseer can no longer prevent, the way to count the contribution to the harm, the references for
  long-term power and for the overseer (implicit)
* `D`, `hD`: the data of the rule; it is lawful where this is needed
* `b`: the strengths of the parts of the rule (implicit)
* `p`, `h`: the behaviour of the robot, which keeps these limits
* `U`, `j`: how much more another action can be worth to the robot at most, and a bound on the
  number of its actions (implicit)
* `k`, `hk`: how many choices are left at most
* `e`, `e₀`, `hn`, `hL`, `he`, `h0`: how near the model is to it: the exponents of the factors in
  each step and at the end; not negative
* `N'`, `hN'`, `hS'`: the hierarchy that is right; it is lawful, and its laws are laws of chances
* `β`, `hβ0`, `hβ`: a lower bound on the strength of this limit, which is positive
* `hr`: the reference for long-term power is at least the present level
* `hS`: the laws of the robot's model are laws of chances
* `hξ`: the exponent for the differences between people is positive
* `hη`: the exponent of the levels of long-term power is positive
* `s`: the situation

The result is an inequality. -/
theorem KeepsLimits.power_true [Nonempty H] (h : D.KeepsLimits b κ ε harm r m p U j) {β : ℝ}
    (hβ0 : 0 < β) (hβ : ∀ x, β ≤ b.power x) (hr : ∀ s, D.hier.Moves s → D.hier.L p s ≤ r p s)
    (hn : Rough.Near D.hier N' e e₀)
    (hL : ∀ s, Rough.Upto (D.hier.par.η * e₀) (D.hier.edgeVL s) (N'.edgeVL s)) (hD : D.Ok)
    (hN' : N'.Ok) (hS : D.hier.Sound) (hS' : N'.Sound) (hξ : 0 < D.hier.par.ξ)
    (hη : 0 < D.hier.par.η) (he : 0 ≤ e) (h0 : 0 ≤ e₀) (hk : N'.Choices k) (s : Sit ι St) :
    N'.L p s ≤ N'.endMean (N'.L p) p s + k s * (budget b U j / β) +
      N'.base.rank s * (e / D.hier.par.η) +
        (Rough.lasting D.hier.par e e₀ (D.hier.base.rank s) + e₀) := by
  have hf := hn.frame
  have hE := (OpenHier.asWorld_runs hN' hS' hf).events h.allowed
  have h1 := h.power_world_upto hβ0 hβ hr hη hD hS (OpenHier.asWorld_runs hN' hS' hf)
    (OpenHier.counts_asWorld hf hk _) he (hn.upto he hS) s []
  have h2 := OpenHier.endIn_mono hE (e := D.hier.L p) (e' := fun s => N'.L p s + e₀)
    (fun s hs => by
      obtain ⟨h3, h4⟩ := OpenHier.ended_iff.1 hs
      have h5 := OpenHier.VL_edge (N := D.hier) p h3 h4
      have h6 := OpenHier.VL_edge (N := N') p ((hf.hand_none s).1 h3) ((hf.atEdge s).trans h4)
      have h7 := OpenHier.VL_pos hD.hier hS h.laws s
      have h8 := OpenHier.VL_pos hN' hS' (hn.laws.2 h.laws) s
      have h9 := hL s
      rw [← h5, ← h6] at h9
      have h10 := (abs_le.1 ((Rough.levelL_upto hη h7 h8).2 h9)).2
      have h11 : N'.L p s = levelL D.hier.par.η (N'.VL p s) := by
        rw [← hn.par]
        rfl
      have h12 : D.hier.L p s = levelL D.hier.par.η (D.hier.VL p s) := rfl
      rw [h11, h12]
      linarith) s []
  rw [OpenHier.endIn_add_const hE, OpenHier.endIn_asWorld hN' hf hE,
    OpenHier.endIn_asWorld hN' hf hE] at h2
  rw [OpenHier.endIn_asWorld hN' hf hE] at h1
  have h3 := (abs_le.1 (Rough.near_lasting hn hL hD.hier hN' hS hS' hξ hη he h0 h.laws s)).1
  linarith

end HierProposal

end SafeAgents
