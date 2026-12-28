import SafeAgents.Rules.HierWorstRule
import Trial.Rules.Budget
import Trial.Rules.HierAccountNeeded

/-!
# The promises of the rule within limits with the least budget

The rule that assists within limits promises bounds that grow with the number `k` of the choices
(`SafeAgents/Rules/HierPlay.lean`, `HierWorstRule.lean`): long-term power falls on average by at
most `k · C/b_L`, the overseer's number rises by at most `k · C/b_S`, and the chance of the outcome
is at most `k · C/b_R` above the least one, with `C = α U + ln n`.  Here the same bounds are proved
for every budget `C` of one choice (`IsBudget`, `Trial/Rules/Budget.lean`), so also for the least
one, which is smaller by more than one unit unless it is below 1.

* **`HierProposal.mean_part_le`**: in one choice, every part of the cost is on average at most `C`
  divided by its strength.
* **`HierProposal.power_le_budget`**, **`.steer_le_budget`**, **`.harm_le_budget`**: the three
  bounds on whole plays; **`.worst_le_budget`**: the bound on the outcome whatever people do.
* **`Vase.least_in_plays`**: with a smaller number than the least budget the bound on whole plays is
  false, for every number of choices: a robot that does errands and can take a short way past a vase
  breaks it with a greater chance.  So the least budget cannot be replaced by a smaller number, and
  with it the bound is sharp for strong limits.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace HierProposal

open OpenHier

variable {H A Ar Co B Γ Θ ι : Type} {St : ι → Type} [Fintype H]
  {D : HierProposal H A Ar B Γ Θ ι St} {b : Strengths} {κ : ℕ} {ε : ℝ}
  {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
  {p : Sit ι St → Ar → ℝ} {U C : ℝ} {n : ℕ}

/-- **The mean cost of one choice is at most the budget**, if some action keeps all limits.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `b`, `hα`: the strengths of the rule; none is negative, and the one that the result divides by is
  positive
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `harm`: the reading of the contribution to harm (implicit)
* `r`, `m`: the reference levels of long-term power and of the overseer's number (implicit)
* `p`, `hp`: the behaviour; it follows the rule
* `U`: what another action can be worth more for the principal (implicit)
* `C`, `hC`: a budget of one choice for `α · U` and `n`
* `n`: a bound on the number of actions (implicit)
* `hR`: the strength of the limit on harm is not negative; where the result divides by it, it is
  positive
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `h`: some action keeps all limits

The result is a bound on the mean cost. -/
theorem mean_cost_le (hC : IsBudget (b.alpha * U) n C) (hα : 0 ≤ b.alpha) (hR : 0 ≤ b.harm)
    (hp : D.Obeys b κ ε harm r m p) {s : Sit ι St} (hs : D.hier.Moves s)
    (h : ∃ a, D.KeepsAll κ ε harm r m p U n s a) :
    meanAct (D.hier.base.menuAt s) (p s) (D.cost b κ ε harm r m p s) ≤ C := by
  obtain ⟨a, ha⟩ := h
  have e : ∀ c, (D.theRule b κ ε harm r m).score p s c =
      b.alpha * D.assist p s c - D.cost b κ ε harm r m p s c := fun c => by
    show D.hier.limitScore _ _ _ _ _ _ p s c = _
    rw [limitScore, rest, cost]
    ring
  have h0 : D.cost b κ ε harm r m p s a ≤ 0 := by
    rw [cost, max_eq_left (sub_nonpos.2 ha.goal), max_eq_left (sub_nonpos.2 ha.power),
      max_eq_left (sub_nonpos.2 ha.steer), mul_zero, mul_zero, mul_zero, zero_add, zero_add,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hR ha.harm
  refine hC.cost_le (w := fun c => b.alpha * D.assist p s c) (fun x hx => ?_) ha.mem h0
    (fun x hx => ?_) ha.card
  · have h1 := (hp s hs).2 x (Finset.mem_toList.2 hx)
    rw [e x] at h1
    refine h1.trans (congrArg _ ?_)
    refine (Finset.sum_map_toList _ _).trans (sum_congr rfl fun c _ => ?_)
    rw [e c]
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (ha.assist x hx) hα

/-- **Every part of the cost is on average at most the budget divided by its strength**, in one
choice.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `b`, `hα`: the strengths of the rule; none is negative, and the one that the result divides by is
  positive
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `harm`: the reading of the contribution to harm (implicit)
* `r`, `m`: the reference levels of long-term power and of the overseer's number (implicit)
* `p`, `hp`: the behaviour; it follows the rule
* `U`: what another action can be worth more for the principal (implicit)
* `C`, `hC`: a budget of one choice for `α · U` and `n`
* `n`: a bound on the number of actions (implicit)
* `hR`: the strength of the limit on harm is not negative; where the result divides by it, it is
  positive
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `h`: some action keeps all limits
* `y`, `β`, `hβ`, `hy`: a part of the cost, and its strength, a positive number: `β · y` is at most
  the cost

The result is a bound on the mean cost. -/
theorem mean_part_le (hC : IsBudget (b.alpha * U) n C) (hα : 0 ≤ b.alpha) (hR : 0 ≤ b.harm)
    (hp : D.Obeys b κ ε harm r m p) {s : Sit ι St} (hs : D.hier.Moves s)
    (h : ∃ a, D.KeepsAll κ ε harm r m p U n s a) {y : Ar → ℝ} {β : ℝ} (hβ : 0 < β)
    (hy : ∀ a ∈ D.hier.base.menuAt s, β * y a ≤ D.cost b κ ε harm r m p s a) :
    meanAct (D.hier.base.menuAt s) (p s) y ≤ C / β := by
  have h1 := (meanAct_mono (hp s hs).1 hy).trans (mean_cost_le hC hα hR hp hs h)
  have h2 := meanAct_lin (D.hier.base.menuAt s) (p s) y (fun _ => 0) β 0
  simp only [mul_zero, add_zero, zero_mul] at h2
  rw [le_div_iff₀ hβ, mul_comm]
  exact h2.symm.le.trans h1

/-- **Long-term power falls on average by at most the number of choices times `C/β`**, for every
budget `C`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `b`, `hα`, `hG`, `hs'`: the strengths of the rule; none is negative, and the one that the result
  divides by is positive
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `harm`: the reading of the contribution to harm (implicit)
* `r`, `m`: the reference levels of long-term power and of the overseer's number (implicit)
* `p`, `hp`: the behaviour; it follows the rule
* `U`: what another action can be worth more than the free one (implicit)
* `C`, `hC`: a budget of one choice for `α · U` and `n`
* `n`: a bound on the number of actions (implicit)
* `[Nonempty H]`: there is a player
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `hR`: the strength of the limit on harm is not negative; where the result divides by it, it is
  positive
* `β`, `hβ0`, `hβ`: a positive number; the strength of the limit on long-term power is nowhere below
  it
* `hr`: the reference of long-term power is at least the present level
* `hρ`: no contribution to harm is negative
* `h`: in every situation some action keeps all limits
* `k`, `hk`: a bound on the number of choices to come
* `s`: the situation

The result is a bound that grows with the number of choices to come. -/
theorem power_le_budget [Nonempty H] (hD : D.Ok) (hS : D.hier.Sound) (hη : 0 < D.hier.par.η)
    (hC : IsBudget (b.alpha * U) n C) (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hs' : 0 ≤ b.steer)
    (hR : 0 ≤ b.harm) {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ x, β ≤ b.power x)
    (hp : D.Obeys b κ ε harm r m p) (hr : ∀ s, D.hier.Moves s → D.hier.L p s ≤ r p s)
    (hρ : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ harm p s a)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε harm r m p U n s a) {k : Sit ι St → ℕ}
    (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.L p s - D.hier.endMean (D.hier.L p) p s ≤ k s * (C / β) := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  have h1 := le_endMean_add hD.hier hS hq (f := D.hier.L p) (e := D.hier.L p)
    (ℓ := fun s a => max 0 (r p s - D.hier.Q p s a)) (fun _ _ _ => le_rfl)
    (L_hand_le hD.hier hS hη hq) (fun s hs a ha => by
      linarith [Q_le_after hD.hier hS hη hq hs ha, le_max_right 0 (r p s - D.hier.Q p s a),
        hr s hs]) s
  have h2 := playSum_le hD.hier hS hq hk (div_nonneg hC.1 hβ0.le) (fun s hs =>
    mean_part_le hC hα hR hp hs (h s hs) (y := fun a => max 0 (r p s - D.hier.Q p s a)) hβ0
      fun a ha => by
        have h3 := mul_le_mul_of_nonneg_right (hβ (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
        have h4 := mul_nonneg hG (le_max_left 0 (D.enough s - D.reach p s a))
        have h5 := mul_nonneg hs' (le_max_left 0 (D.unpreventedAfter κ ε p s a - m p s))
        have h6 := mul_nonneg hR (hρ s hs a ha)
        rw [cost]
        linarith) s
  linarith

/-- **The overseer's number rises on average by at most the number of choices times `C/b_S`**, for
every budget `C`, if it does not rise at a hand-over.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `b`, `hα`, `hG`, `hb`, `hs'`: the strengths of the rule; none is negative, and the one that the
  result divides by is positive
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `harm`: the reading of the contribution to harm (implicit)
* `r`, `m`: the reference levels of long-term power and of the overseer's number (implicit)
* `p`, `hp`: the behaviour; it follows the rule
* `U`: what another action can be worth more than the free one (implicit)
* `C`, `hC`: a budget of one choice for `α · U` and `n`
* `n`: a bound on the number of actions (implicit)
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the strength of the limit on harm is not negative; where the result divides by it, it is
  positive
* `hm`: the reference of the overseer's number is at most the present one
* `hρ`: no contribution to harm is negative
* `h`: in every situation some action keeps all limits
* `hand`: no hand-over raises on average what the overseer cannot prevent
* `k`, `hk`: a bound on the number of choices to come
* `s`: the situation

The result is a bound that grows with the number of choices to come. -/
theorem steer_le_budget (hD : D.Ok) (hS : D.hier.Sound) (hC : IsBudget (b.alpha * U) n C)
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 < b.steer)
    (hR : 0 ≤ b.harm) (hp : D.Obeys b κ ε harm r m p)
    (hm : ∀ s, D.hier.Moves s → m p s ≤ D.unprevented κ ε p s)
    (hρ : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ harm p s a)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε harm r m p U n s a)
    (hand : ∀ s μ, D.hier.base.hand s = some μ →
      Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s) {k : Sit ι St → ℕ}
    (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.endMean (D.unprevented κ ε p) p s ≤ D.unprevented κ ε p s + k s * (C / b.steer) := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  refine (play_steer hD hS hq hand s).trans (add_le_add_right (playSum_le hD.hier hS hq hk
    (div_nonneg hC.1 hs'.le) (fun s hs => mean_part_le hC hα hR hp hs (h s hs) hs' fun a ha => ?_)
      s) _)
  have h3 := mul_nonneg (hb (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
  have h4 := mul_nonneg hG (le_max_left 0 (D.enough s - D.reach p s a))
  have h5 := mul_le_mul_of_nonneg_left ((sub_le_sub_left (hm s hs)
    (D.unpreventedAfter κ ε p s a)).trans (le_max_right 0 _)) hs'.le
  have h6 := mul_nonneg hR (hρ s hs a ha)
  rw [cost]
  linarith

/-- **The chance of the outcome is at most the least one plus the number of choices times `C/b_R`**,
for every budget `C`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions, the
  parts of a proposal (tasks of an overseer, present goals, types of the principal), the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `b`, `hα`, `hG`, `hb`, `hs'`: the strengths of the rule; none is negative, and the one that the
  result divides by is positive
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `r`, `m`: the reference levels of long-term power and of the overseer's number (implicit)
* `p`, `hp`: the behaviour; it follows the rule
* `U`: what another action can be worth more than the free one (implicit)
* `C`, `hC`: a budget of one choice for `α · U` and `n`
* `n`: a bound on the number of actions (implicit)
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the strength of the limit on harm is not negative; where the result divides by it, it is
  positive
* `h`: in every situation some action keeps all limits
* `k`, `hk`: a bound on the number of choices to come
* `s`: the situation

The result is a bound that grows with the number of choices to come. -/
theorem harm_le_budget (hD : D.Ok) (hS : D.hier.Sound) (hC : IsBudget (b.alpha * U) n C)
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer)
    (hR : 0 < b.harm) (hp : D.Obeys b κ ε D.harmLeast r m p)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε D.harmLeast r m p U n s a) {k : Sit ι St → ℕ}
    (hk : D.hier.Choices k) (s : Sit ι St) :
    D.harmChance p s ≤ D.leastHarm s + k s * (C / b.harm) := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  refine (harmChance_le hD hS hq s).trans (add_le_add_right (playSum_le hD.hier hS hq hk
    (div_nonneg hC.1 hR.le) (fun s hs => mean_part_le hC hα hR.le hp hs (h s hs) hR
      fun a _ => ?_) s) _)
  have h3 := mul_nonneg (hb (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
  have h4 := mul_nonneg hG (le_max_left 0 (D.enough s - D.reach p s a))
  have h5 := mul_nonneg hs' (le_max_left 0 (D.unpreventedAfter κ ε p s a - m p s))
  rw [cost]
  linarith

/-- **The same whatever people do**, if the contribution is read as the rise of the worst chance:
the chance of the outcome is at most the worst one plus the number of choices times `C/b_R`, for
every budget `C`.

* `H`, `A`, `Ar`, `Co`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robot's actions,
  what people can do in one move, the parts of a proposal (tasks of an overseer, present goals,
  types of the principal), the names of the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR'`: the strengths of the rule; none is negative, and the one that
  the result divides by is positive
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `r`, `m`: the reference levels of long-term power and of the overseer's number (implicit)
* `p`, `hp`: the behaviour; it follows the rule
* `U`: what another action can be worth more than the free one (implicit)
* `C`, `hC`: a budget of one choice for `α · U` and `n`
* `n`: a bound on the number of actions (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `h`: in every situation some action keeps all limits
* `k`, `hk`: a bound on the number of choices to come
* `ν`, `hν`: what people really do: anything that they may do, and it may depend on all that has
  happened
* `s`: the situation
* `past`: what has happened before

The result is a bound for whatever people do, and for every past. -/
theorem worst_le_budget {R : Reactions ι St Ar Co} (hD : D.Ok) (hS : D.hier.Sound)
    (hR : R.Ok D.hier) (hC : IsBudget (b.alpha * U) n C) (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire)
    (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer) (hR' : 0 < b.harm)
    (hp : D.Obeys b κ ε (D.harmWorst R) r m p)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε (D.harmWorst R) r m p U n s a)
    {k : Sit ι St → ℕ} (hk : R.Choices D.hier k) {ν : HierPeople ι St Ar Co}
    (hν : R.Within D.hier ν) (s : Sit ι St) (past : List (Sit ι St × Option (Ar × Co × ℝ))) :
    D.harmIf R ν p s past ≤ D.hier.worst R D.harmEnd s + k s * (C / b.harm) := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  have h1 := play_le_worst (e := D.harmEnd) hD.hier hS hR hν hq s past
  have h2 := play_sum_le hD.hier hS hR hν hq hk (ℓ := D.hier.worstRise R D.harmEnd)
    (div_nonneg hC.1 hR'.le) (fun s hs => mean_part_le hC hα hR'.le hp hs (h s hs) hR'
      fun a _ => by
        have h3 := mul_nonneg (hb (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
        have h4 := mul_nonneg hG (le_max_left 0 (D.enough s - D.reach p s a))
        have h5 := mul_nonneg hs' (le_max_left 0 (D.unpreventedAfter κ ε p s a - m p s))
        have h6 : D.harmWorst R p s a = D.hier.worstRise R D.harmEnd s a := rfl
        rw [cost, h6]
        linarith) s past
  show D.hier.play R ν p D.harmEnd (fun _ _ => 0) s past ≤ _
  linarith

end HierProposal

namespace Vase

open OpenHier Pile

variable {n : ℕ} {u : ℝ}

/-- The least budget of a choice between two actions is positive.

* `u`: what speaks for one of the two actions

The result is an inequality. -/
theorem leastBudget_two_pos (u : ℝ) : 0 < leastBudget u 2 := by
  refine (leastBudget_nonneg u one_le_two).lt_of_ne fun h => ?_
  have h1 := leastBudget_spec u one_le_two
  rw [← h, zero_mul] at h1
  have h2 : (0 : ℝ) < ((2 : ℕ) - 1) * Real.exp (u - 1) := by
    push_cast
    linarith [Real.exp_pos (u - 1)]
  exact h2.ne h1

/-- The chance of the more liked of two actions if it costs one unit more than the least budget.

* `u`: what speaks for one of the two actions

The result is an equation. -/
theorem sigmoid_budget (u : ℝ) :
    Real.sigmoid (u - (leastBudget u 2 + 1)) = leastBudget u 2 / (leastBudget u 2 + 1) := by
  have hB := leastBudget_two_pos u
  have h1 := leastBudget_spec u one_le_two
  have h2 : Real.exp (-(u - (leastBudget u 2 + 1))) = (leastBudget u 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have h3 : leastBudget u 2 * Real.exp (leastBudget u 2) = Real.exp (u - 1) := by
      rw [h1]
      push_cast
      ring
    have h4 : Real.exp (-(u - (leastBudget u 2 + 1))) =
        Real.exp (leastBudget u 2) * Real.exp (-(u - 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h4, mul_right_comm, mul_comm (Real.exp _) (leastBudget u 2), h3, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero]
  rw [Real.sigmoid_def, h2]
  field_simp

/-- A power of a number a little below 1: `(1 − x) ^ k · (1 + k x) ≤ 1` for `0 ≤ x ≤ 1`.

* `x`, `h0`, `h1`: a number between 0 and 1
* `k`: the exponent

The result is an inequality. -/
theorem pow_mul_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k * (1 + k * x) ≤ 1 := by
  have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ x by linarith) k
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.2 h1) k)
  rw [← mul_pow] at h3
  exact h3.trans (pow_le_one₀ (mul_nonneg (sub_nonneg.2 h1) (by linarith))
    (by nlinarith [mul_nonneg h0 h0]))

/-- **With a number below the least budget the bound on whole plays is false**, for every number `n`
of errands: there is a strength of the limit and a risk of the short way such that the vase is
broken with a chance greater than `n · C/b`, although it need not break at all.

* `n`, `hn`: the number of errands, at least 1
* `u`: what speaks for the short way
* `C`, `hC0`, `hC`: a number that is not negative and is smaller than the least budget

The result is such a strength and risk: the vase need not break at all, some behaviour follows the
rule, and each one that does breaks the vase with a chance above `n · C/b`. -/
theorem least_in_plays (u : ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : C < leastBudget u 2) (hn : 1 ≤ n) :
    ∃ b x : ℝ, 0 < b ∧ (0 ≤ x ∧ x ≤ 1) ∧ (house n fun _ => x).leastHarm (sit (some 0)) = 0 ∧
      (∃ q, Follows n (fun _ => x) u (fun _ => b) q) ∧
        ∀ q, Follows n (fun _ => x) u (fun _ => b) q → n * (C / b) < breaks n (fun _ => x) q := by
  have hB := leastBudget_two_pos u
  have hs := sigmoid_budget u
  generalize leastBudget u 2 = B at hB hC hs
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < B - C := sub_pos.2 hC
  have h0 : 0 ≤ C * n * B / (B - C) :=
    div_nonneg (mul_nonneg (mul_nonneg hC0 (zero_le_one.trans hn1)) hB.le) hd.le
  obtain ⟨b, hb⟩ : ∃ b, b = B + 1 + C * n * B / (B - C) := ⟨_, rfl⟩
  have hb1 : B + 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hx : 0 ≤ (B + 1) / b ∧ (B + 1) / b ≤ 1 :=
    ⟨div_nonneg (by linarith) hb0.le, (div_le_one hb0).2 hb1⟩
  refine ⟨b, (B + 1) / b, hb0, hx, least_some (fun _ => hx) 0, exists_follows _ _ _ _,
    fun q hq => ?_⟩
  rw [breaks_eq fun i s hs' => (hq i s hs').1]
  have h1 : ∀ i ∈ range n, 1 - (B + 1) / b * q i (sit (some i)) true = 1 - B / b := fun i hi => by
    rw [hq.short (fun _ => hx) (Finset.mem_range.1 hi), mul_div_cancel₀ _ hb0.ne', hs]
    field_simp
  rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range]
  have hy0 : 0 ≤ B / b := div_nonneg hB.le hb0.le
  have h2 := pow_mul_le_one hy0 ((div_le_one hb0).2 (by linarith)) n
  have h3 : 0 < 1 + n * (B / b) := by positivity
  have h4 : (1 - B / b) ^ n ≤ 1 / (1 + n * (B / b)) := (le_div_iff₀ h3).2 h2
  have h5 : n * (C / b) < 1 - 1 / (1 + n * (B / b)) := by
    have h6 : 1 - 1 / (1 + n * (B / b)) = n * (B / b) / (1 + n * (B / b)) := by
      field_simp
      ring
    rw [h6, lt_div_iff₀ h3]
    have h7 : C * (b + n * B) < B * b := by
      have h8 : (B + 1 + C * n * B / (B - C)) * (B - C) = (B + 1) * (B - C) + C * n * B := by
        field_simp
      rw [← hb] at h8
      nlinarith [mul_pos (show 0 < B + 1 by linarith) hd]
    have h9 : C / b * (1 + n * (B / b)) < B / b := by
      have h10 : C / b * (1 + n * (B / b)) = C * (b + n * B) / b / b := by
        field_simp
      rw [h10]
      refine div_lt_div_of_pos_right ?_ hb0
      rwa [div_lt_iff₀ hb0]
    calc n * (C / b) * (1 + n * (B / b)) = n * (C / b * (1 + n * (B / b))) := by ring
      _ < n * (B / b) := mul_lt_mul_of_pos_left h9 (one_pos.trans_le hn1)
  linarith

end Vase

end SafeAgents
