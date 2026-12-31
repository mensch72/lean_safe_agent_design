import Trial.GoalFree.OnlyPossibleOther

/-!
# The order-one mixed family is the greatest metric

At exponent one, taking roots and convex means does not enlarge the rule `BlockWeights`:
its admissible sets are convex and upward closed.  Consequently `mixedPossible 1` is exactly
`mostPossible`, situation by situation.
-/

namespace SafeAgents

namespace GoalFree

/-- At exponent one, the root weights for `BlockWeights` are just the block weights. -/
theorem rootWeights_block_one (S : Situation) :
    RootWeights BlockWeights 1 S = {b | BlockWeights S b} := by
  ext b
  simp only [RootWeights, Set.mem_ofPred_eq, Real.rpow_one, BlockWeights]
  tauto

/-- Block weights form a convex set: all their defining constraints are linear inequalities. -/
theorem convex_blockWeights (S : Situation) :
    Convex ℝ {b : S.Out → ℝ | BlockWeights S b} := by
  intro b hb b' hb' x x' hx hx' hxx
  constructor
  · intro y
    change 0 ≤ x * b y + x' * b' y
    exact add_nonneg (mul_nonneg hx (hb.1 y)) (mul_nonneg hx' (hb'.1 y))
  · intro C hC
    change 1 ≤ ∑ y ∈ C, (x * b y + x' * b' y)
    calc
      1 = x * 1 + x' * 1 := by rw [mul_one, mul_one, hxx]
      _ ≤ x * (∑ y ∈ C, b y) + x' * (∑ y ∈ C, b' y) :=
        add_le_add (mul_le_mul_of_nonneg_left (hb.2 C hC) hx)
          (mul_le_mul_of_nonneg_left (hb'.2 C hC) hx')
      _ = ∑ y ∈ C, (x * b y + x' * b' y) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]

/-- Taking a convex mean of order-one root block weights, and then increasing the weights,
 gives exactly the block weights again. -/
theorem mixedWeights_block_one {S : Situation} {b : S.Out → ℝ} :
    MixedWeights BlockWeights 1 S b ↔ BlockWeights S b := by
  constructor
  · rintro ⟨d, hd, hdb⟩
    rw [rootWeights_block_one, (convex_blockWeights S).convexHull_eq] at hd
    refine ⟨fun y => (hd.1 y).trans (hdb y), fun C hC => ?_⟩
    exact (hd.2 C hC).trans (Finset.sum_le_sum fun y _ => hdb y)
  · intro hb
    refine ⟨b, ?_, fun _ => le_rfl⟩
    rw [rootWeights_block_one, (convex_blockWeights S).convexHull_eq]
    exact hb

/-- The order-one mixed rule based on `BlockWeights` is extensionally equal to `BlockWeights`. -/
theorem mixedWeights_block_one_eq : MixedWeights BlockWeights 1 = BlockWeights := by
  funext S b
  exact propext mixedWeights_block_one

/-- **The first member of the second family is the greatest metric.**  This holds in every
situation, without assuming that the situation is valid or that the order and delay rate have
their intended signs. -/
theorem mixedPossible_one (β s : ℝ) (S : Situation) :
    mixedPossible 1 β s S = mostPossible β s S := by
  unfold mixedPossible mostPossible
  rw [mixedWeights_block_one_eq]

end GoalFree

end SafeAgents
