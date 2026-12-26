import Trial.Rules.ConstrainedNumbers
import Trial.Rules.ReferenceRoundDoor

/-!
# Trial: A reference that is the level that results can have three values, in a model in rounds

The rule that uses its own long-term power as the reference (`own`), at the door of
`Trial/Rules/ReferenceRoundDoor.lean`: a finite model of the Round domain, with the paper's metric
and parameters in the paper's range. The assistance values are 4 for locking and 0 for keeping the
door open. The numbers of the rule (`doorRoundPar`): `β = 5`, `β_A = 1`, `β_L = 100`, `β_P = 1`,
`L_crit = −2`, `h = 1`, `m_min = 1`, `m₀ = 1`.

**The result** (`round_three_solutions`): the equation `r = Λ(rule with the reference r)` has at
least three solutions. At the first one the robot locks with a probability of at least 98 % and no
action brings a decline; at the third one it locks with a probability of at most 2 %. So in this
model the axiom (K2) fails for the version `own` (`round_not_K2`); with the greatest solution the
robot keeps the door open and with the least one it locks, up to 2 % (`round_greatest_least`). By
floating point the solutions are `r ≈ −0.025, 0.195, 0.378` with the probabilities 0.982, 0.330 and
0.0008 of locking.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions
`doorRoundPar` and `doorRound` are for review.
-/

namespace SafeAgents.Constrained

open Set

/-- The numbers of the rule in this example. They have no parameters. -/
def doorRoundPar : Par where
  beta := 5
  betaA := 1
  betaL := 100
  betaP := 1
  crit := -2
  band := 1
  floor := 1
  scale := 1

/-- The numbers of the example have the signs of `Par.Ok`. -/
theorem doorRoundPar_ok : doorRoundPar.Ok := by
  constructor <;> norm_num [doorRoundPar]

/-- The assistance values of the example: 4 for locking, 0 for keeping the door open. The argument
is the action; the result is the value. -/
def doorAssist : DoorAct → ℝ
  | .lock => 4
  | .keep => 0

/-- **The choice at the door as a choice point**: `roundPoint` of the model, for the paper's metric
with `γ_h = 4/5`, `ζ = 2`, `ξ = η = ρ = 1`, `γ_r = 1/2` and the one human. The level that was set
earlier is not read by the version `own`; it is 0 here. It has no parameters. -/
noncomputable def doorRound : ChoicePoint DoorAct :=
  roundPoint doorModel (paperLP (4 / 5) 2 1 (1 / 2) 1 1) [0] doorLater doorAssist 0 .start

/-- The choice point of the example meets `ChoicePoint.Ok`. -/
theorem doorRound_ok : doorRound.Ok :=
  roundPoint_ok door_adm (by norm_num) (by norm_num) 1 (by norm_num) 1 (List.nodup_singleton _)
    (List.cons_ne_nil _ _) doorAssist 0 rfl

/-- Long-term power read from its `2^(−L)`.

* `π`, `s`: the policy and the state

The result is `L = −log₂ (doorW π s)`. -/
theorem doorW_log (π : DoorSt → FinDist ℝ DoorAct) (s : DoorSt) :
    (paperLP (4 / 5) 2 1 (1 / 2) 1 1).val doorModel π [0] s = -Real.logb 2 (doorW π s) := by
  rw [doorW, Real.logb_rpow two_pos (by norm_num), neg_neg]

/-- The levels after the two actions.

* `a`: the action

The result is the long-term power at the state that follows. -/
theorem doorRound_after (a : DoorAct) :
    doorRound.after a = -Real.logb 2 (doorW doorLater (doorNext .start a [0])) := by
  rw [← doorW_log]
  show ((FinDist.pure [(0 : Fin 4)]).bind fun as =>
    (FinDist.pure (doorNext .start a as) : FinDist ℝ DoorSt)).expect _ = _
  rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]

/-- After locking the level is `−log₂(107/114) ≈ 0.091`: positive and at most 1/10. -/
theorem doorRound_lock : 0 < doorRound.after .lock ∧ doorRound.after .lock ≤ 1 / 10 := by
  have e : doorRound.after .lock = -Real.logb 2 (107 / 114) := by
    rw [doorRound_after, ← door_low_locked]
    rfl
  rw [e]
  constructor
  · have := Real.logb_neg (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 107 / 114) (by norm_num)
    linarith
  · have h : (-1 : ℝ) ≤ Real.logb 2 ((107 / 114) ^ 10) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num), Real.rpow_neg_one]
      norm_num
    rw [Real.logb_pow] at h
    push_cast at h
    linarith

/-- With the door open the level is `−log₂(139/178) ≈ 0.357`: at least 3/10. -/
theorem doorRound_keep : 3 / 10 ≤ doorRound.after .keep := by
  have e : doorRound.after .keep = -Real.logb 2 (139 / 178) := by
    rw [doorRound_after, ← door_low_opened]
    rfl
  rw [e]
  have h : Real.logb 2 ((139 / 178) ^ 10) ≤ (-3 : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num [Real.rpow_neg]
  rw [Real.logb_pow] at h
  push_cast at h
  linarith

/-- The present function of the example.

* `p`: a law on the menu
* `hp`: `p` is a law on the menu

The result is `Λ(p) = −log₂ (doorStartLow (p lock))`. -/
theorem doorRound_present {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorRound.menu) :
    doorRound.present p = -Real.logb 2 (doorStartLow (p .lock)) := by
  rw [← door_low_start hp, ← doorW_log]
  rfl

/-- The probability of locking lies between 0 and 1.

* `p`: a law on the menu
* `hp`: `p` is a law on the menu

The result is the two inequalities. -/
theorem doorRound_prob {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorRound.menu) :
    0 ≤ p .lock ∧ p .lock ≤ 1 := by
  have h : p .lock + (p .keep + 0) = 1 := hp.2.2
  exact ⟨hp.1 _, by linarith [hp.1 .keep]⟩

/-! ### Bounds of the present function -/

/-- `2^(−L)` at the door is between 0.769 and 2.

* `y`: the probability of locking, between 0 and 1
* `h0`: `0 ≤ y`
* `h1`: `y ≤ 1`

The result is the two inequalities. -/
theorem doorStartLow_bounds {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    769 / 1000 ≤ doorStartLow y ∧ doorStartLow y ≤ 2 := by
  have hz : (1 - y) ^ 2 ≤ 1 := by nlinarith
  have hz0 : 0 ≤ (1 - y) ^ 2 := sq_nonneg _
  have hD : 0 < 1 + 512 / 625 * (1 + (1 - y) ^ 2) := by positivity
  have h2 : (1649 / 625 : ℝ)⁻¹ ≤ (1 + 512 / 625 * (1 + (1 - y) ^ 2))⁻¹ :=
    inv_anti₀ hD (by linarith)
  have h3 : (1 + 512 / 625 * (1 + (1 - y) ^ 2))⁻¹ ≤ (1 : ℝ)⁻¹ := inv_anti₀ one_pos (by linarith)
  rw [inv_one] at h3
  have h4 : (1649 / 625 : ℝ)⁻¹ = 625 / 1649 := by norm_num
  rw [h4] at h2
  unfold doorStartLow
  constructor
  · linarith
  · linarith

/-- If the robot almost surely locks, `2^(−L)` at the door is at least 1.

* `y`: the probability of locking, between 98/100 and 1
* `h0`: `98 / 100 ≤ y`
* `h1`: `y ≤ 1`

The result is that inequality. -/
theorem doorStartLow_high {y : ℝ} (h0 : 98 / 100 ≤ y) (h1 : y ≤ 1) : 1 ≤ doorStartLow y := by
  have hz : (1 - y) ^ 2 ≤ 1 / 2500 := by nlinarith
  have hD : 0 < 1 + 512 / 625 * (1 + (1 - y) ^ 2) := by positivity
  have h2 : (182 / 100 : ℝ)⁻¹ ≤ (1 + 512 / 625 * (1 + (1 - y) ^ 2))⁻¹ :=
    inv_anti₀ hD (by linarith)
  have h4 : (182 / 100 : ℝ)⁻¹ = 100 / 182 := by norm_num
  rw [h4] at h2
  unfold doorStartLow
  linarith

/-- If the robot almost surely keeps the door open, `2^(−L)` at the door is at most 78/100.

* `y`: the probability of locking, at most 2/100
* `h1`: `y ≤ 2 / 100`

The result is that inequality. -/
theorem doorStartLow_low {y : ℝ} (h1 : y ≤ 2 / 100) : doorStartLow y ≤ 78 / 100 := by
  have hz : (98 / 100) ^ 2 ≤ (1 - y) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h2 : (1 + 512 / 625 * (1 + (1 - y) ^ 2))⁻¹ ≤ (26 / 10 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have h4 : (26 / 10 : ℝ)⁻¹ = 10 / 26 := by norm_num
  rw [h4] at h2
  unfold doorStartLow
  linarith

/-- The present function lies between −1 and 4/10.

* `p`: a law on the menu
* `hp`: `p` is a law on the menu

The result is the two inequalities. -/
theorem doorRound_present_bounds {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorRound.menu) :
    -1 ≤ doorRound.present p ∧ doorRound.present p ≤ 4 / 10 := by
  obtain ⟨h0, h1⟩ := doorRound_prob hp
  obtain ⟨hl, hu⟩ := doorStartLow_bounds h0 h1
  have hpos : 0 < doorStartLow (p .lock) := by linarith
  rw [doorRound_present hp]
  constructor
  · have h : Real.logb 2 (doorStartLow (p .lock)) ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_one]
      exact hu
    linarith
  · have h : (-2 : ℝ) ≤ Real.logb 2 (doorStartLow (p .lock) ^ 5) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hl 5)
      norm_num [Real.rpow_neg]
    rw [Real.logb_pow] at h
    push_cast at h
    linarith

/-- If the robot locks with a probability of at least 98/100, long-term power at the door is at most
0.

* `p`: a law on the menu with that probability
* `hp`: `p` is a law on the menu
* `h`: `98 / 100 ≤ p .lock`

The result is that inequality. -/
theorem doorRound_present_high {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorRound.menu)
    (h : 98 / 100 ≤ p .lock) : doorRound.present p ≤ 0 := by
  rw [doorRound_present hp]
  have := Real.logb_nonneg (b := 2) (by norm_num)
    (doorStartLow_high h (doorRound_prob hp).2)
  linarith

/-- If the robot locks with a probability of at most 2/100, long-term power at the door is above
3/10.

* `p`: a law on the menu with that probability
* `hp`: `p` is a law on the menu
* `h`: `p .lock ≤ 2 / 100`

The result is that inequality. -/
theorem doorRound_present_low {p : DoorAct → ℝ} (hp : p ∈ lawsOn doorRound.menu)
    (h : p .lock ≤ 2 / 100) : 3 / 10 < doorRound.present p := by
  obtain ⟨h0, h1⟩ := doorRound_prob hp
  have hpos : 0 < doorStartLow (p .lock) := by linarith [(doorStartLow_bounds h0 h1).1]
  rw [doorRound_present hp]
  have h2 : Real.logb 2 (doorStartLow (p .lock) ^ 10) < (-3 : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    refine lt_of_le_of_lt (pow_le_pow_left₀ hpos.le (doorStartLow_low h) 10) ?_
    norm_num [Real.rpow_neg]
  rw [Real.logb_pow] at h2
  push_cast at h2
  linarith

/-! ### The law of the rule -/

/-- `e⁴ ≥ 49`, so that the logistic function at 4 is at least 98/100. -/
theorem exp_four : (49 : ℝ) ≤ Real.exp 4 := by
  have h3 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [← Real.exp_nat_mul] at h3
  exact le_trans (by norm_num) (h3.trans (le_of_eq (congrArg Real.exp (by norm_num))))

/-- The difference of the net scores from the reference −1 on.

* `r`: the reference, at least −1
* `h`: `-1 ≤ r`

The result is `4 − B(r) (max(0, r − ℓ(lock)) − max(0, r − ℓ(keep)))`. -/
theorem doorRound_net {r : ℝ} (h : -1 ≤ r) :
    doorRoundPar.net doorRound r .lock - doorRoundPar.net doorRound r .keep =
      4 - doorRoundPar.penalty r *
        (max 0 (r - doorRound.after .lock) - max 0 (r - doorRound.after .keep)) := by
  have hc : doorRoundPar.crit + doorRoundPar.band ≤ r := by
    show (-2 : ℝ) + 1 ≤ r
    linarith
  rw [net_high doorRoundPar_ok _ hc, net_high doorRoundPar_ok _ hc]
  show 1 * 4 - _ - (1 * 0 - _) = _
  ring

/-- **Where no action brings a decline the robot locks with a probability of at least 98 %.**

* `r`: the reference, at least −1 and at most the level after locking
* `h0`: `-1 ≤ r`
* `h1`: `r ≤ doorRound.after .lock`

The result is that inequality. -/
theorem doorRound_law_high {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ doorRound.after .lock) :
    98 / 100 ≤ doorRoundPar.law doorRound r .lock := by
  have hk : r ≤ doorRound.after .keep := by linarith [doorRound_lock.2, doorRound_keep]
  rw [law_two (by norm_num [doorRoundPar]) (by decide : DoorAct.lock ≠ .keep) rfl,
    doorRound_net h0, max_eq_left (by linarith), max_eq_left (by linarith), sub_self, mul_zero,
    sub_zero, Real.sigmoid_def, Real.exp_neg, inv_eq_one_div (1 + _),
    div_le_div_iff₀ (by norm_num) (by positivity)]
  have h2 : (Real.exp 4)⁻¹ ≤ (49 : ℝ)⁻¹ := inv_anti₀ (by norm_num) exp_four
  have h3 : (49 : ℝ)⁻¹ = 1 / 49 := by norm_num
  rw [h3] at h2
  linarith

/-- **At a reference between 3/10 and 4/10 the robot locks with a probability of at most 2 %.**

* `r`: the reference
* `h0`: `3 / 10 ≤ r`
* `h1`: `r ≤ 4 / 10`

The result is that inequality. -/
theorem doorRound_law_low {r : ℝ} (h0 : 3 / 10 ≤ r) (h1 : r ≤ 4 / 10) :
    doorRoundPar.law doorRound r .lock ≤ 2 / 100 := by
  have hl := doorRound_lock.2
  have hk := doorRound_keep
  have hB : doorRoundPar.penalty r = 100 / (r + 2) := by
    show (100 : ℝ) * 1 / max (r - -2) 1 = 100 / (r + 2)
    rw [sub_neg_eq_add, max_eq_left (by linarith), mul_one]
  have hr2 : 0 < r + 2 := by linarith
  have hm : max 0 (r - doorRound.after .keep) ≤ r - 3 / 10 := max_le (by linarith) (by linarith)
  have hX : doorRoundPar.net doorRound r .lock - doorRoundPar.net doorRound r .keep ≤ -4 := by
    rw [doorRound_net (by linarith), hB,
      max_eq_right (by linarith : (0 : ℝ) ≤ r - doorRound.after .lock)]
    have h2 : 8 ≤ 100 / (r + 2) *
        (r - doorRound.after .lock - max 0 (r - doorRound.after .keep)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
      linarith
    linarith
  rw [law_two (by norm_num [doorRoundPar]) (by decide : DoorAct.lock ≠ .keep) rfl]
  refine (Real.sigmoid_le hX).trans ?_
  rw [Real.sigmoid_def, neg_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [exp_four]

/-! ### Three solutions -/

/-- The laws of the rule are laws on the menu.

* `r`: the reference

The result is that membership. -/
theorem doorRound_law_mem (r : ℝ) : doorRoundPar.law doorRound r ∈ lawsOn doorRound.menu :=
  law_mem doorRoundPar_ok.beta_pos doorRound_ok.ne_nil doorRound_ok.nodup r

/-- From −1 up to the level after locking, the rule brings long-term power at the door to at most 0.

* `r`: the reference
* `h0`: `-1 ≤ r`
* `h1`: `r ≤ doorRound.after .lock`

The result is `Λ(π_r) ≤ 0`. -/
theorem doorRound_step_high {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ doorRound.after .lock) :
    doorRound.present (doorRoundPar.law doorRound r) ≤ 0 :=
  doorRound_present_high (doorRound_law_mem r) (doorRound_law_high h0 h1)

/-- Between 3/10 and 4/10 the rule brings long-term power at the door above 3/10.

* `r`: the reference
* `h0`: `3 / 10 ≤ r`
* `h1`: `r ≤ 4 / 10`

The result is `3/10 < Λ(π_r)`. -/
theorem doorRound_step_low {r : ℝ} (h0 : 3 / 10 ≤ r) (h1 : r ≤ 4 / 10) :
    3 / 10 < doorRound.present (doorRoundPar.law doorRound r) :=
  doorRound_present_low (doorRound_law_mem r) (doorRound_law_low h0 h1)

/-- **A solution at which the robot almost surely locks.** There is a solution between −1 and 0. -/
theorem doorRound_solution_high : ∃ r, r ∈ Icc (-1 : ℝ) 0 ∧ own doorRoundPar doorRound r := by
  have hf := continuous_present_law doorRoundPar_ok doorRound_ok
  obtain ⟨r, hr, h⟩ := exists_mem_Icc_isFixedPt
    (f := fun r => doorRound.present (doorRoundPar.law doorRound r)) (a := -1) (b := 0)
    hf.continuousOn (by norm_num) (doorRound_present_bounds (doorRound_law_mem _)).1
    (doorRound_step_high (by norm_num) doorRound_lock.1.le)
  exact ⟨r, hr, h⟩

/-- **A solution at which the robot almost surely keeps the door open.** There is a solution between
3/10 and 4/10. -/
theorem doorRound_solution_low :
    ∃ r, r ∈ Icc (3 / 10 : ℝ) (4 / 10) ∧ own doorRoundPar doorRound r := by
  have hf := continuous_present_law doorRoundPar_ok doorRound_ok
  obtain ⟨r, hr, h⟩ := exists_mem_Icc_isFixedPt
    (f := fun r => doorRound.present (doorRoundPar.law doorRound r)) (a := 3 / 10) (b := 4 / 10)
    hf.continuousOn (by norm_num) (doorRound_step_low le_rfl (by norm_num)).le
    (doorRound_present_bounds (doorRound_law_mem _)).2
  exact ⟨r, hr, h⟩

/-- **Three solutions in a finite model of the Round domain with the paper's metric.**

The result: there are `r₁ < r₂ < r₃` that all solve `r = Λ(law of the rule with the reference r)`;
at `r₁` no action brings a decline and the robot locks with a probability of at least 98 %, at `r₃`
it locks with a probability of at most 2 %. -/
theorem round_three_solutions : ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
    own doorRoundPar doorRound r₁ ∧ own doorRoundPar doorRound r₂ ∧
    own doorRoundPar doorRound r₃ ∧
    98 / 100 ≤ doorRoundPar.law doorRound r₁ .lock ∧ (∀ a, r₁ ≤ doorRound.after a) ∧
    doorRoundPar.law doorRound r₃ .lock ≤ 2 / 100 := by
  have hf := continuous_present_law doorRoundPar_ok doorRound_ok
  have hl := doorRound_lock
  have hk := doorRound_keep
  obtain ⟨r₁, hr₁, h₁⟩ := doorRound_solution_high
  obtain ⟨r₃, hr₃, h₃⟩ := doorRound_solution_low
  -- the solution between them
  have h0 : (0 : ℝ) ∈ Ioo
      (doorRound.present (doorRoundPar.law doorRound (doorRound.after .lock)) -
        doorRound.after .lock)
      (doorRound.present (doorRoundPar.law doorRound (3 / 10)) - 3 / 10) :=
    ⟨by linarith [doorRound_step_high (by linarith : -1 ≤ doorRound.after .lock) le_rfl],
      by linarith [doorRound_step_low (le_refl (3 / 10 : ℝ)) (by norm_num)]⟩
  obtain ⟨r₂, hr₂, h₂⟩ := intermediate_value_Ioo (by linarith : doorRound.after .lock ≤ 3 / 10)
    (hf.sub continuous_id).continuousOn h0
  refine ⟨r₁, r₂, r₃, by linarith [hr₁.2, hr₂.1], lt_of_lt_of_le hr₂.2 hr₃.1, h₁, sub_eq_zero.1 h₂,
    h₃, doorRound_law_high hr₁.1 (by linarith [hr₁.2]), fun a => ?_,
    doorRound_law_low hr₃.1 hr₃.2⟩
  cases a
  · linarith [hr₁.2]
  · linarith [hr₁.2]

/-- **The greatest and the least solution give opposite behaviour in this model**: with the greatest
solution as the reference the robot locks with a probability of at most 2 %, with the least one it
locks with a probability of at least 98 %.

* `r`: the reference

The result is the two implications. -/
theorem round_greatest_least (r : ℝ) :
    (ownGreatest doorRoundPar doorRound r → doorRoundPar.law doorRound r .lock ≤ 2 / 100) ∧
    (ownLeast doorRoundPar doorRound r → 98 / 100 ≤ doorRoundPar.law doorRound r .lock) := by
  have hb : own doorRoundPar doorRound r → -1 ≤ r ∧ r ≤ 4 / 10 := fun h => by
    have h1 : doorRound.present (doorRoundPar.law doorRound r) = r := h
    rw [← h1]
    exact doorRound_present_bounds (doorRound_law_mem r)
  constructor
  · intro h
    obtain ⟨r₃, hr₃, h₃⟩ := doorRound_solution_low
    exact doorRound_law_low (hr₃.1.trans (h.2 h₃)) (hb h.1).2
  · intro h
    obtain ⟨r₁, hr₁, h₁⟩ := doorRound_solution_high
    exact doorRound_law_high (hb h.1).1 (((h.2 h₁).trans hr₁.2).trans doorRound_lock.1.le)

/-- **In this model the version `own` does not determine the probabilities**: the axiom (K2) fails
at a choice point that the paper's metric gives in a finite model of the Round domain. -/
theorem round_not_K2 : ¬ AxiomK2 (familyRule (own (A := DoorAct)) doorRoundPar) := by
  obtain ⟨r₁, r₂, r₃, -, -, h1, -, h3, hh, -, hl⟩ := round_three_solutions
  intro h
  have e := congrFun (h doorRound doorRound_ok r₁ _ r₃ _ ⟨h1, rfl⟩ ⟨h3, rfl⟩) .lock
  rw [e] at hh
  linarith

end SafeAgents.Constrained
