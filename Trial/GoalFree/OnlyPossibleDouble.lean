import Trial.GoalFree.OnlyPossibleOther

/-!
# Invariance under doubling outcomes

`outcomeDouble S` replaces every outcome `y` by two copies `(y, 0)` and `(y, 1)`.  Each copy has
half the original probability and volume, and the original delay.  Thus the two copies have exactly
the same incidence for every plan.

For every `WeightRule A`, the loss is unchanged by this operation.  Weights are pushed forward by
repeating them on both copies.  In the reverse direction, `WeightRule.relabel` allows one copy to be
selected independently for each original outcome; choosing a copy with the smaller summand proves
the reverse inequality.  Consequently every metric constructed by `weightPower`, including both
known families, is invariant under outcome doubling on valid situations.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {A : ∀ S : Situation, (S.Out → ℝ) → Prop} {ρ s r q β : ℝ} {S : Situation}

/-- Two identical copies of every outcome, with probabilities and volumes halved. -/
noncomputable abbrev outcomeDouble (S : Situation) : Situation where
  Out := S.Out × Fin 2
  menu := ⟨S.menu.Opt, fun i z => S.menu.law i z.1 / 2⟩
  vol := fun z => S.vol z.1 / 2
  delay := fun z => S.delay z.1

/-- Doubling outcomes preserves validity. -/
theorem ok_outcomeDouble (hS : S.Ok) : (outcomeDouble S).Ok where
  menu i := by
    constructor
    · intro z
      exact div_nonneg ((hS.menu i).1 z.1) (by norm_num)
    · rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      calc
        (∑ y, (S.menu.law i y / 2 + S.menu.law i y / 2)) = ∑ y, S.menu.law i y := by
          apply Finset.sum_congr rfl
          intro y hy
          ring
        _ = 1 := (hS.menu i).2
  vol z := div_pos (hS.vol z.1) (by norm_num)
  delay z := hS.delay z.1

/-- The possible outcomes of a plan are unchanged by doubling. -/
theorem outcomeDouble_law_ne_zero (i : S.menu.Opt) (z : (outcomeDouble S).Out) :
    (outcomeDouble S).menu.law i z ≠ 0 ↔ S.menu.law i z.1 ≠ 0 := by
  simp

/-- The loss weight of either copy is half the original loss weight. -/
theorem lossWeight_outcomeDouble (ρ s : ℝ) (z : (outcomeDouble S).Out) :
    lossWeight ρ s (outcomeDouble S) z = lossWeight ρ s S z.1 / 2 := by
  simp only [lossWeight]
  ring

/-- Repeating an admissible weight on both copies keeps it admissible. -/
theorem WeightRule.admissible_outcomeDouble (hA : WeightRule A) {b : S.Out → ℝ}
    (hb : A S b) : A (outcomeDouble S) (fun z => b z.1) := by
  refine hA.relabel (S := outcomeDouble S) (T := S) (f := id) (g := fun z => z.1) hb ?_ ?_
  · intro z
    exact hA.nonneg hb z.1
  · intro i z hz
    exact ⟨(outcomeDouble_law_ne_zero i z).1 hz, le_rfl⟩

/-- Selecting one copy independently for each original outcome gives an admissible weight. -/
theorem WeightRule.admissible_select_outcomeDouble (hA : WeightRule A)
    {b : (outcomeDouble S).Out → ℝ} (hb : A (outcomeDouble S) b) (g : S.Out → Fin 2) :
    A S (fun y => b (y, g y)) := by
  refine hA.relabel (S := S) (T := outcomeDouble S) (f := id) (g := fun y => (y, g y)) hb ?_ ?_
  · intro y
    exact hA.nonneg hb (y, g y)
  · intro i y hy
    exact ⟨(outcomeDouble_law_ne_zero (S := S) i (y, g y)).2 hy, le_rfl⟩

/-- Repeating a weight on both copies preserves its weighted sum. -/
theorem weightSum_outcomeDouble_repeat (ρ s : ℝ) (b : S.Out → ℝ) :
    weightSum ρ s (outcomeDouble S) (fun z => b z.1) = weightSum ρ s S b := by
  rw [weightSum, weightSum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Fin.sum_univ_two]
  simp only [lossWeight_outcomeDouble]
  ring

/-- One summand for a copy, used to choose the cheaper copy. -/
noncomputable def outcomeDoubleCost (ρ s : ℝ) (b : (outcomeDouble S).Out → ℝ)
    (y : S.Out) (c : Fin 2) : ℝ :=
  lossWeight ρ s (outcomeDouble S) (y, c) * b (y, c) ^ (1 + ρ)

/-- If the selected copy has the smaller summand for each outcome, pulling the weights back does
not increase the weighted sum. -/
theorem weightSum_select_outcomeDouble_le (ρ s : ℝ) (b : (outcomeDouble S).Out → ℝ)
    (g : S.Out → Fin 2)
    (hg : ∀ y c, outcomeDoubleCost ρ s b y (g y) ≤ outcomeDoubleCost ρ s b y c) :
    weightSum ρ s S (fun y => b (y, g y)) ≤ weightSum ρ s (outcomeDouble S) b := by
  rw [weightSum, weightSum, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro y hy
  rw [Fin.sum_univ_two]
  have h0 := hg y 0
  have h1 := hg y 1
  simp only [outcomeDoubleCost, lossWeight_outcomeDouble] at h0 h1
  rw [lossWeight_outcomeDouble, lossWeight_outcomeDouble]
  linarith

/-- Every weight rule has exactly the same loss before and after outcome doubling. -/
theorem WeightRule.weightLoss_outcomeDouble (hA : WeightRule A) (ρ s : ℝ) (hS : S.Ok) :
    weightLoss A ρ s (outcomeDouble S) = weightLoss A ρ s S := by
  have hD := ok_outcomeDouble hS
  apply le_antisymm
  · refine hA.le_loss hS fun b hb => ?_
    rw [← weightSum_outcomeDouble_repeat ρ s b]
    exact hA.loss_le hD (hA.admissible_outcomeDouble hb)
  · refine hA.le_loss hD fun b hb => ?_
    have hex : ∀ y : S.Out, ∃ c : Fin 2, ∀ c',
        outcomeDoubleCost ρ s b y c ≤ outcomeDoubleCost ρ s b y c' := by
      intro y
      obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 2))
        (fun c => outcomeDoubleCost ρ s b y c) ⟨0, Finset.mem_univ _⟩
      exact ⟨c, fun c' => hmin c' (Finset.mem_univ _)⟩
    choose g hg using hex
    have hsel : A S (fun y => b (y, g y)) := hA.admissible_select_outcomeDouble hb g
    exact (hA.loss_le hS hsel).trans (weightSum_select_outcomeDouble_le ρ s b g hg)

/-- Every metric constructed from a weight rule is invariant under outcome doubling. -/
theorem WeightRule.weightPower_outcomeDouble (hA : WeightRule A) (ρ s : ℝ) (hS : S.Ok) :
    weightPower A ρ s (outcomeDouble S) = weightPower A ρ s S := by
  unfold weightPower
  rw [hA.weightLoss_outcomeDouble ρ s hS]

/-- The least endpoint is invariant under outcome doubling. -/
theorem leastPossible_outcomeDouble (β s : ℝ) (hS : S.Ok) :
    leastPossible β s (outcomeDouble S) = leastPossible β s S :=
  planWeights_rule.weightPower_outcomeDouble (-β) s hS

/-- The greatest endpoint is invariant under outcome doubling. -/
theorem mostPossible_outcomeDouble (β s : ℝ) (hS : S.Ok) :
    mostPossible β s (outcomeDouble S) = mostPossible β s S :=
  blockWeights_rule.weightPower_outcomeDouble (-β) s hS

/-- Every member of the first known family is invariant under outcome doubling. -/
theorem betweenPossible_outcomeDouble (hr : 1 ≤ r) (β s : ℝ) (hS : S.Ok) :
    betweenPossible r β s (outcomeDouble S) = betweenPossible r β s S :=
  (costWeights_rule hr).weightPower_outcomeDouble (-β) s hS

/-- Every member of the second known family is invariant under outcome doubling. -/
theorem mixedPossible_outcomeDouble (hq : 1 ≤ q) (β s : ℝ) (hS : S.Ok) :
    mixedPossible q β s (outcomeDouble S) = mixedPossible q β s S :=
  (blockWeights_rule.mixed hq).weightPower_outcomeDouble (-β) s hS

/-- For an abstract only-possible metric, doubling preserves the endpoint interval of the original
situation, even though no representation by a weight rule is assumed. -/
theorem OnlyPossibleMetric.outcomeDouble_between {X : Situation → ℝ}
    (hX : OnlyPossibleMetric β s X) (hβ : β < 0) (hS : S.Ok) :
    leastPossible β s S ≤ X (outcomeDouble S) ∧
      X (outcomeDouble S) ≤ mostPossible β s S := by
  have h := hX.between hβ (ok_outcomeDouble hS)
  rwa [leastPossible_outcomeDouble β s hS, mostPossible_outcomeDouble β s hS] at h

end GoalFree

end SafeAgents
