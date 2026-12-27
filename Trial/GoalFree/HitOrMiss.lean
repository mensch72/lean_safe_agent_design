import SafeAgents.GoalFree.Between
import SafeAgents.GoalFree.Family
import SafeAgents.GoalFree.MeanOrder
import SafeAgents.GoalFree.OptionsMean
import SafeAgents.GoalFree.RegularisedLots
import Trial.Power.RemarksLevels

/-!
# Many plans that mostly fail: one example for all the metrics without goals

A person has `2^n` plans. Each plan hits a target of its own with the chance `c`. Otherwise it
fails, and all failures look alike (`hitOrMiss c n`). How many bits of power is this?

The answer follows from the axioms alone, for each metric that meets them:

* `targets_power`: a free choice among `2^n` sure outcomes is worth `n` bits.
* `hitOrMiss_bits`: if power after a lot is the mean in bits, the example is worth `c n` bits. This
  holds for the regularised version of Klyubin's empowerment, and so for Klyubin's empowerment
  itself.
* `hitOrMiss_mean`: if the numbers of options after a lot are averaged with the order `β`, the
  example is worth `1/β · log₂ (c 2^(β n) + 1 − c)` bits.
* `hitOrMiss_power`: the individual power of the published note counts `c 2^n + 1 − c` options.

**`hitOrMiss_numbers`** puts in 1024 plans and the chance `1/8`: Klyubin's empowerment is 1.25 bits,
the individual power 7.0 bits, and the metrics between the two lie at `1/β · log₂ (1/8 · 1024^β +
7/8)`.
-/

namespace SafeAgents.GoalFree

open Finset

/-- **A free choice among `2^n` sure outcomes**, built from choices between two halves. Each outcome
has the volume 1 and comes at once.

The result is a situation for each number `n`. -/
noncomputable def targets : ℕ → Situation
  | 0 => sure 1 0
  | n + 1 => (targets n).choice (targets n)

/-- These situations meet the laws of a situation.

* `n`: there are `2^n` outcomes

The result is the list of the laws. -/
theorem targets_ok : ∀ n, (targets n).Ok
  | 0 => ok_sure one_pos le_rfl
  | n + 1 => (targets_ok n).choice (targets_ok n)

/-- **`2^n` plans that mostly fail**: with the chance `c` a plan hits a target of its own. Otherwise
it fails, and all failures are one outcome. It is written as a lot that decides whether the choice
of the target counts.

* `c`: the chance of a hit
* `n`: there are `2^n` plans

The result is a situation. -/
noncomputable def hitOrMiss (c : ℝ) (n : ℕ) : Situation :=
  lot (fun b : Bool => if b then c else 1 - c) fun b => if b then targets n else sure 1 0

/-- Both sides of the lot meet the laws of a situation.

* `n`: there are `2^n` targets
* `b`: the side of the lot: `true` for a hit

The result is the list of the laws. -/
theorem hitOrMiss_ok (n : ℕ) (b : Bool) : (if b then targets n else sure 1 0 : Situation).Ok := by
  cases b
  · exact ok_sure one_pos le_rfl
  · exact targets_ok n

variable {X : Situation → ℝ}

/-- **A free choice among `2^n` sure outcomes is worth `n` bits**, for each metric with the shared
axioms for which numbers of options add up.

* `X`: the metric (implicit)
* `hX`: the shared axioms hold for `X`
* `ho`: over a choice the numbers of options add up
* `n`: there are `2^n` outcomes

The result is the equation. -/
theorem targets_power (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) : ∀ n : ℕ, X (targets n) = n
  | 0 => by rw [targets, sureWorld_of hX, Nat.cast_zero]
  | n + 1 => by
    have h := ho _ _ (targets_ok n) (targets_ok n)
    rw [targets_power hX ho n, ← two_mul, ← Real.rpow_one_add' zero_le_two (by positivity)] at h
    have h1 := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h
    rw [targets, h1]
    push_cast
    ring

/-- **The example, if numbers of options after a lot are averaged with the order `β`.**

* `X`: the metric (implicit)
* `hX`: the shared axioms hold for `X`
* `ho`: over a choice the numbers of options add up
* `β`: the order of the mean (implicit)
* `hm`: the axiom about the mean of order `β`
* `c`, `h0`, `h1`: the chance of a hit, above 0 and below 1
* `n`: there are `2^n` plans

The result is the equation for `2^(β X)`. -/
theorem hitOrMiss_mean (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) {β : ℝ}
    (hm : AxiomSeenLotMean β X) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (n : ℕ) :
    (2 : ℝ) ^ (β * X (hitOrMiss c n)) = c * 2 ^ (β * n) + (1 - c) := by
  have h := hm Bool (fun b : Bool => if b then c else 1 - c)
    (fun b => if b then targets n else sure 1 0) (fun b => by cases b <;> simp [h0, h1])
    (by simp) (hitOrMiss_ok n)
  have h2 : X (sure 1 0) = 0 := sureWorld_of hX
  rw [Fintype.sum_bool] at h
  simp only [ite_true, Bool.false_eq_true, ite_false, targets_power hX ho, h2,
    mul_zero, Real.rpow_zero, mul_one] at h
  exact h

/-- **The example, if power after a lot is the mean in bits**: `c n` bits.

* `X`: the metric (implicit)
* `hX`: the list of axioms of the regularised version of Klyubin's empowerment
* `c`, `h0`, `h1`: the chance of a hit, above 0 and below 1
* `n`: there are `2^n` plans

The result is the equation. -/
theorem hitOrMiss_bits (hX : RegAxioms X) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (n : ℕ) :
    X (hitOrMiss c n) = c * n := by
  have h := hX.seenLotBits Bool (fun b : Bool => if b then c else 1 - c)
    (fun b => if b then targets n else sure 1 0) (fun b => by cases b <;> simp [h0, h1])
    (by simp) (hitOrMiss_ok n)
  have h2 : X (sure 1 0) = 0 := sureWorld_of hX.shared
  rw [Fintype.sum_bool] at h
  simp only [ite_true, Bool.false_eq_true, ite_false, targets_power hX.shared hX.optionsAdd,
    h2, mul_zero, add_zero] at h
  exact h

/-- **The example for the individual power**: it counts `c 2^n + 1 − c` options.

* `ζ`, `r`: the exponent of the chances and the rate of time
* `c`, `h0`, `h1`: the chance of a hit, above 0 and below 1
* `n`: there are `2^n` plans

The result is the equation. -/
theorem hitOrMiss_power (ζ r : ℝ) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (n : ℕ) :
    power ζ r (hitOrMiss c n) = 1 / ζ * Real.logb 2 (c * 2 ^ n + (1 - c)) := by
  have h2 : value ζ r (sure 1 0) = 1 := by
    rw [value_sure, mul_zero, neg_zero, Real.exp_zero, Real.one_rpow, Real.one_rpow, mul_one]
  have h3 : ∀ n, value ζ r (targets n) = 2 ^ n := fun n => by
    induction n with
    | zero => rw [targets, h2, pow_zero]
    | succ n ih => rw [targets, value_choice ζ r (targets_ok n) (targets_ok n), ih]; ring
  rw [power, hitOrMiss, value_lot ζ r (fun b => by cases b <;> simp [h0, h1]) (hitOrMiss_ok n),
    Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, h2, h3, mul_one]

/-- **1024 plans that hit with the chance `1/8`.**

The result: Klyubin's empowerment is 1.25 bits; the individual power with `ζ = 1` and `r = 0` is 7.0
bits, up to 0.04; and the metric of order `β` between the two is `1/β · log₂ (1/8 · 1024^β + 7/8)`.
-/
theorem hitOrMiss_numbers : klyubin (hitOrMiss (1 / 8) 10) = 1.25 ∧
    |power 1 0 (hitOrMiss (1 / 8) 10) - 7.0| ≤ 0.04 ∧
    ∀ β : ℝ, 0 < β → β < 1 → betweenPower β 1 0 (hitOrMiss (1 / 8) 10) =
      1 / β * Real.logb 2 (1 / 8 * 1024 ^ β + 7 / 8) := by
  refine ⟨?_, ?_, fun β h0 h1 => ?_⟩
  · rw [← regKlyubin_one, hitOrMiss_bits (regAxioms_regKlyubin le_rfl le_rfl) (by norm_num)
      (by norm_num)]
    norm_num
  · rw [hitOrMiss_power 1 0 (by norm_num) (by norm_num)]
    have h1 := (Remarks.logb_between (x := 128.875) (n := 30) (p := 210) (q := 211) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    norm_num at h1 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨h2, h3⟩ := betweenPower_axioms h0 h1 (le_refl (1 : ℝ)) (le_refl (0 : ℝ))
    have h4 := hitOrMiss_mean (h2.shared (seenLot_of_mean h0 h3)) h2.optionsAdd h3 (c := 1 / 8)
      (by norm_num) (by norm_num) 10
    have h5 : (2 : ℝ) ^ (β * ((10 : ℕ) : ℝ)) = 1024 ^ β := by
      rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
      norm_num
    rw [h5] at h4
    have h6 := congrArg (Real.logb 2) h4
    rw [Real.logb_rpow two_pos (by norm_num), show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at h6
    rw [← h6]
    field_simp

end SafeAgents.GoalFree
