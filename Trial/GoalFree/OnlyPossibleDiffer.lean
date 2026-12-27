import Trial.GoalFree.OnlyPossibleTwo

/-!
# Metrics for which only counts what is possible: the two metrics differ

**An example.** There are three outcomes and three plans; each plan avoids one of the outcomes and
leads to the other two with a chance of 1/2 each. A set that no plan is sure to avoid has at least
two outcomes, so the weights 1/2 are admissible for `BlockWeights`. For a plan drawn at random the
weights of the three outcomes add up to 2, so for `PlanWeights` the best that one can do are the
weights 2/3.

So the axioms on options, the order of the mean after a seen lot and the powers of all sure outcomes
do not determine a metric for which only counts what is possible (`two_onlyPossible`).

Definition: `threeWays`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {A : ∀ S : Situation, (S.Out → ℝ) → Prop} {ρ s : ℝ}

/-- the power of a sure outcome is the same for all admissible weights.

* `hA`, `h0`, `ha`, `hδ`: `GoalFree.WeightRule A`; `0 < ρ`; `0 < a`; `0 ≤ δ`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays
* `a`: the volume (implicit), with `ha`: positive
* `δ`: the delay (implicit), with `hδ`: not negative

The result is the equation. -/
theorem WeightRule.power_sure (hA : WeightRule A) (h0 : 0 < ρ) (s : ℝ) {a : ℝ} (ha : 0 < a)
    {δ : ℝ} (hδ : 0 ≤ δ) : weightPower A ρ s (sure a δ) = -(1 / ρ) * Real.logb 2 a - s * δ := by
  have hS := ok_sure ha hδ
  have u : ∀ f : Unit → ℝ, ∑ y, f y = f () := fun f => Fintype.sum_unique f
  have e : weightLoss A ρ s (sure a δ) = a * 2 ^ (ρ * (s * δ)) := by
    refine le_antisymm ((hA.loss_le hS (hA.one hS)).trans (le_of_eq ?_))
      (hA.le_loss hS fun b hb => ?_)
    · refine (u _).trans ?_
      show a * 2 ^ (ρ * (s * δ)) * (1 : ℝ) ^ (1 + ρ) = _
      rw [Real.one_rpow, mul_one]
    · have h1 := hA.large hS hb
      have h2 : ∑ y, b y = b () := u b
      rw [h2] at h1
      refine le_trans ?_ (u _).ge
      exact le_mul_of_one_le_right (mul_pos ha (Real.rpow_pos_of_pos two_pos _)).le
        (Real.one_le_rpow h1 (by linarith))
  rw [weightPower, e, Real.logb_mul ha.ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

/-- **three plans, each of which avoids one of three outcomes** and leads to each of the other two
with a chance of 1/2. The outcomes have the volume 1 and come at once.

The result is the situation. -/
noncomputable def threeWays : Situation :=
  ⟨Fin 3, ⟨Fin 3, fun i y => if (y : Fin 3) = i then 0 else 1 / 2⟩, fun _ => 1, fun _ => 0⟩

/-- it is a situation with its laws.

The result is the three laws. -/
theorem ok_threeWays : threeWays.Ok :=
  ⟨fun i => ⟨fun y => by
      have h : ∀ y i : Fin 3, 0 ≤ if y = i then (0 : ℝ) else 1 / 2 := fun y i => by
        split_ifs <;> norm_num
      exact h y i, by
      have h : ∀ j : Fin 3, ∑ y : Fin 3, (if y = j then (0 : ℝ) else 1 / 2) = 1 := fun j => by
        fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
      exact h i⟩,
    fun _ => one_pos, fun _ => le_rfl⟩

/-- the sum for weights on the three outcomes.

* `ρ`: minus the order of the mean after a seen lot
* `s`: the rate of the delays
* `b`: the weights

The result is the equation. -/
theorem weightSum_threeWays (ρ s : ℝ) (b : Fin 3 → ℝ) :
    weightSum ρ s threeWays b = ∑ y : Fin 3, b y ^ (1 + ρ) :=
  Finset.sum_congr rfl fun y _ => by
    show (1 : ℝ) * 2 ^ (ρ * (s * 0)) * b y ^ (1 + ρ) = _
    simp

/-- the weight 1/2 on each of the three outcomes is admissible for `BlockWeights`: no plan is sure
to avoid a set of two outcomes, but some plan is sure to avoid a single one.

The result is the property. -/
theorem half_threeWays : BlockWeights threeWays fun _ => 1 / 2 := by
  refine ⟨fun _ => by norm_num, fun C hC => ?_⟩
  obtain ⟨y, hy, -⟩ := hC (0 : Fin 3)
  obtain ⟨z, hz, hz'⟩ := hC y
  have yz : z ≠ y := fun e => hz' (ite_eq_left e)
  have h2 : 2 ≤ C.card := Finset.one_lt_card.2 ⟨z, hz, y, hy, yz⟩
  have h3 : (2 : ℝ) ≤ C.card := by exact_mod_cast h2
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- with `BlockWeights` the loss is at most `3 (1/2)^(1 + ρ)`.

* `ρ`: minus the order of the mean after a seen lot
* `s`: the rate of the delays

The result is the inequality. -/
theorem block_threeWays (ρ s : ℝ) :
    weightLoss BlockWeights ρ s threeWays ≤ 3 * (1 / 2) ^ (1 + ρ) := by
  refine (blockWeights_rule.loss_le ok_threeWays half_threeWays).trans
    (le_of_eq ((weightSum_threeWays ρ s _).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- with `PlanWeights` the loss is at least `3 (2/3)^(1 + ρ)`.

* `h0`: `0 < ρ`
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays

The result is the inequality. -/
theorem plan_threeWays (h0 : 0 < ρ) (s : ℝ) :
    3 * (2 / 3) ^ (1 + ρ) ≤ weightLoss PlanWeights ρ s threeWays := by
  classical
  refine planWeights_rule.le_loss ok_threeWays fun b hb => ?_
  have b0 : ∀ y : Fin 3, 0 ≤ b y := planWeights_rule.nonneg hb
  have two : 2 ≤ ∑ y : Fin 3, b y := by
    obtain ⟨p, hp, h⟩ := hb
    have p1 : ∑ i : Fin 3, p i = 1 := hp.2
    have e : ∀ y : Fin 3, 1 - p y ≤ b y := fun y => by
      refine le_trans (le_of_eq ?_) (h y)
      have : ∀ i : Fin 3, (if threeWays.menu.law i y = 0 then 0 else p i)
          = p i - if i = y then p i else 0 := fun i => by
        by_cases e : y = i
        · have : threeWays.menu.law i y = 0 := ite_eq_left e
          rw [ite_eq_left this, ite_eq_left e.symm, sub_self]
        · have : threeWays.menu.law i y ≠ 0 := by
            show (if y = i then (0 : ℝ) else 1 / 2) ≠ 0
            rw [ite_eq_right e]
            norm_num
          rw [ite_eq_right this, ite_eq_right (Ne.symm e), sub_zero]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (this i).symm)
      have q : ∑ i : Fin 3, (p i - if i = y then p i else 0) = 1 - p y := by
        have q1 : ∑ i : Fin 3, (p i - if i = y then p i else 0)
            = ∑ i : Fin 3, p i - ∑ i : Fin 3, if i = y then p i else 0 := Finset.sum_sub_distrib _ _
        have q2 : (∑ i : Fin 3, if i = y then p i else 0) = p y := by
          refine (Finset.sum_eq_single y (fun i _ h => ite_eq_right h)
            fun h => absurd (Finset.mem_univ _) h).trans (ite_eq_left rfl)
        rw [q1, p1, q2]
      exact q.symm
    calc (2 : ℝ) = ∑ y : Fin 3, (1 - p y) := by
          have q : ∑ y : Fin 3, ((1 : ℝ) - p y) = ∑ y : Fin 3, (1 : ℝ) - ∑ y : Fin 3, p y :=
            Finset.sum_sub_distrib _ _
          rw [q, p1]
          norm_num
      _ ≤ _ := Finset.sum_le_sum fun y _ => e y
  refine le_trans ?_ (weightSum_threeWays ρ s b).ge
  have j := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin 3 => (1 : ℝ) / 3) b
    (fun _ _ => by norm_num) (by simp) (fun y _ => b0 y) (by linarith : 1 ≤ 1 + ρ)
  have j1 : ∑ y : Fin 3, 1 / 3 * b y = 1 / 3 * ∑ y : Fin 3, b y := (Finset.mul_sum _ _ _).symm
  rw [j1, ← Finset.mul_sum] at j
  have k : (2 / 3 : ℝ) ^ (1 + ρ) ≤ (1 / 3 * ∑ y : Fin 3, b y) ^ (1 + ρ) :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
  linarith

/-- **on this example the two metrics differ.**

* `h0`: `0 < ρ`
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays

The result is the strict inequality. -/
theorem plan_lt_block (h0 : 0 < ρ) (s : ℝ) :
    weightPower PlanWeights ρ s threeWays < weightPower BlockWeights ρ s threeWays := by
  have h1 : weightLoss BlockWeights ρ s threeWays < weightLoss PlanWeights ρ s threeWays := by
    refine (block_threeWays ρ s).trans_lt (lt_of_lt_of_le ?_ (plan_threeWays h0 s))
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith))
      (by norm_num)
  rw [weightPower, weightPower, neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num)
    (blockWeights_rule.loss_pos h0 s ok_threeWays) h1) (one_div_pos.2 h0)

/-- **at least two metrics for which only counts what is possible**, for each order below 0 and each
rate of the delays.

* `hβ`, `hs`: `β < 0`; `0 ≤ s`
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays (implicit), with `hs`: not negative

The result: two metrics that meet the axioms on options, take the mean of order `β` after a seen
lot, read only what is possible, and agree on all sure outcomes; on some situation the first is less
than the second. -/
theorem two_onlyPossible {β : ℝ} (hβ : β < 0) {s : ℝ} (hs : 0 ≤ s) :
    ∃ X Y : Situation → ℝ,
      (OptionAxioms X ∧ AxiomSeenLotMean β X ∧ AxiomOnlyPossible X) ∧
      (OptionAxioms Y ∧ AxiomSeenLotMean β Y ∧ AxiomOnlyPossible Y) ∧
      (∀ a δ : ℝ, 0 < a → 0 ≤ δ → X (sure a δ) = Y (sure a δ)) ∧
      ∃ S : Situation, S.Ok ∧ X S < Y S := by
  have h0 : 0 < -β := neg_pos.2 hβ
  have hX := planWeights_rule.axioms h0 hs
  have hY := blockWeights_rule.axioms h0 hs
  rw [neg_neg] at hX hY
  exact ⟨_, _, hX, hY, fun a δ ha hδ => by
    rw [planWeights_rule.power_sure h0 s ha hδ,
      blockWeights_rule.power_sure h0 s ha hδ], threeWays, ok_threeWays, plan_lt_block h0 s⟩

end GoalFree

end SafeAgents
