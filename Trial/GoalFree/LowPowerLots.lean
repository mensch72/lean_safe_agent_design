import SafeAgents.GoalFree.Between
import Mathlib.Analysis.MeanInequalities

/-!
# Metrics of an order below 0: a lot that is seen raises power on average

The metrics that `everyOrder_iff` lists differ in what a lot does whose result is seen before
anybody chooses. Before the draw, the metric of order `β` is the mean of order `β` of the values
after it. For `0 ≤ β ≤ 1` this is at least their mean in bits (`familyPower_drawn_lt_iff` in
`LotStrict.lean`). Below 0 it is the other way round.

* **`seen_lot_raises`**: for `β < 0` the value before the draw is at most the mean of the values
  after it. It is less, unless all these values are the same.
-/

namespace SafeAgents.GoalFree
open Finset

/-- **For an order below 0 the draw of a lot raises power on average, in bits**, unless all results
of the lot are worth the same: before the draw, poor results count for more.

* `β`, `hβ`: the order of the mean; below 0
* `X`: the metric (implicit)
* `hX`: after a lot that is seen the metric takes the mean of order `β`
* `C`, `[Fintype C]`: the results of the lot, finitely many
* `γ`, `h0`, `h1`: the chances of the results; positive, with the sum 1
* `S`, `hS`: the situation after each result; it meets the laws of a situation

The result is the inequality, and when it is strict. -/
theorem seen_lot_raises {β : ℝ} (hβ : β < 0) {X : Situation → ℝ} (hX : AxiomSeenLotMean β X)
    {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation} (h0 : ∀ c, 0 < γ c)
    (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) :
    X (lot γ S) ≤ ∑ c, γ c * X (S c) ∧
      (X (lot γ S) < ∑ c, γ c * X (S c) ↔ ∃ c d, X (S c) ≠ X (S d)) := by
  have z0 : ∀ c, 0 < (2 : ℝ) ^ (β * X (S c)) := fun c => Real.rpow_pos_of_pos two_pos _
  have e : ∏ c, ((2 : ℝ) ^ (β * X (S c))) ^ γ c = 2 ^ (β * ∑ c, γ c * X (S c)) := by
    rw [mul_sum, Real.rpow_sum_of_pos two_pos]
    refine prod_congr rfl fun c _ => ?_
    rw [← Real.rpow_mul two_pos.le]
    congr 1
    ring
  have h2 := hX C γ S h0 h1 hS
  constructor
  · have h := Real.geom_mean_le_arith_mean_weighted univ γ (fun c => (2 : ℝ) ^ (β * X (S c)))
      (fun c _ => (h0 c).le) h1 fun c _ => (z0 c).le
    rw [e, ← h2, Real.rpow_le_rpow_left_iff one_lt_two] at h
    exact (mul_le_mul_left_of_neg hβ).1 h
  · have h := Real.geom_mean_lt_arith_mean_weighted_iff_of_pos univ γ
      (fun c => (2 : ℝ) ^ (β * X (S c))) (fun c _ => h0 c) h1 fun c _ => (z0 c).le
    rw [e, ← h2, Real.rpow_lt_rpow_left_iff one_lt_two, mul_lt_mul_left_of_neg hβ] at h
    refine h.trans ⟨fun ⟨c, _, d, _, hcd⟩ => ⟨c, d, fun k => hcd (by simp only [k])⟩,
      fun ⟨c, d, hcd⟩ => ⟨c, mem_univ _, d, mem_univ _, fun k => hcd ?_⟩⟩
    exact mul_left_cancel₀ hβ.ne ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective k)

end SafeAgents.GoalFree
