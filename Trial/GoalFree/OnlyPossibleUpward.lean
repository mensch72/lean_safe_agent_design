import Trial.GoalFree.OnlyPossibleOther

/-!
# Upward closure of admissible-weight rules

Every `WeightRule` can be replaced by its nonnegative upward closure without changing its
loss or power.  Thus, for the classification of `OnlyPossibleMetric`s arising from weight
rules, it suffices to consider upward-closed rules.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {A : ∀ S : Situation, (S.Out → ℝ) → Prop} {ρ s : ℝ} {S : Situation}

/-- Nonnegative weights above an admissible weight, pointwise. -/
def UpWeights (A : ∀ S : Situation, (S.Out → ℝ) → Prop) (S : Situation)
    (b : S.Out → ℝ) : Prop :=
  (∀ y, 0 ≤ b y) ∧ ∃ a : S.Out → ℝ, A S a ∧ ∀ y, a y ≤ b y

/-- An admissible weight belongs to the upward closure of its rule. -/
theorem WeightRule.mem_upWeights (hA : WeightRule A) {b : S.Out → ℝ} (h : A S b) :
    UpWeights A S b :=
  ⟨hA.nonneg h, b, h, fun _ => le_rfl⟩

/-- The upward closure of a weight rule is again a weight rule. -/
theorem WeightRule.upWeights (hA : WeightRule A) : WeightRule (UpWeights A) where
  nonneg h y := h.1 y
  large {S b} hS h := by
    obtain ⟨_, a, ha, hab⟩ := h
    exact (hA.large hS ha).trans (Finset.sum_le_sum fun y _ => hab y)
  one {S} hS := ⟨fun _ => zero_le_one, fun _ => 1, hA.one hS, fun _ => le_rfl⟩
  relabel {S T b b'} f g h hb hfg := by
    obtain ⟨_, a, ha, hab⟩ := h
    refine ⟨hb, b, ?_, fun _ => le_rfl⟩
    apply hA.relabel f g ha hb
    intro j y hj
    exact ⟨(hfg j y hj).1, (hab (g y)).trans (hfg j y hj).2⟩
  pair {S T b b'} h h' := by
    obtain ⟨hb, a, ha, hab⟩ := h
    obtain ⟨hb', a', ha', hab'⟩ := h'
    refine ⟨fun z => mul_nonneg (hb z.1) (hb' z.2), fun z => a z.1 * a' z.2,
      hA.pair ha ha', fun z => ?_⟩
    exact mul_le_mul (hab z.1) (hab' z.2) (hA.nonneg ha' z.2)
      ((hA.nonneg ha z.1).trans (hab z.1))
  split {S T b} hS hT h := by
    obtain ⟨hb, a, ha, hab⟩ := h
    obtain ⟨m, hm, hsec⟩ := hA.split hS hT ha
    refine ⟨m, hA.mem_upWeights hm, fun y => ?_⟩
    rcases hsec y with hy | hy
    · exact Or.inl hy
    · refine Or.inr ⟨fun z => div_nonneg (hb (y, z)) (hA.nonneg hm y),
        fun z => a (y, z) / m y, hy, fun z => ?_⟩
      exact div_le_div_of_nonneg_right (hab (y, z)) (hA.nonneg hm y)
  join {S T b b' l m} h h' l0 m0 lm := by
    obtain ⟨hb, a, ha, hab⟩ := h
    obtain ⟨hb', a', ha', hab'⟩ := h'
    refine ⟨?_, Sum.elim (fun y => l * a y) (fun y => m * a' y),
      hA.join ha ha' l0 m0 lm, ?_⟩
    · intro y
      rcases y with y | y
      · exact mul_nonneg l0 (hb y)
      · exact mul_nonneg m0 (hb' y)
    · intro y
      rcases y with y | y
      · exact mul_le_mul_of_nonneg_left (hab y) l0
      · exact mul_le_mul_of_nonneg_left (hab' y) m0
  part {S T b} hS hT h := by
    obtain ⟨hb, a, ha, hab⟩ := h
    obtain ⟨l, m, l0, m0, lm, hl, hr⟩ := hA.part hS hT ha
    refine ⟨l, m, l0, m0, lm, ?_, ?_⟩
    · rcases hl with hl | hl
      · exact Or.inl hl
      · refine Or.inr ⟨fun y => div_nonneg (hb (Sum.inl y)) l0,
          fun y => a (Sum.inl y) / l, hl, fun y => ?_⟩
        exact div_le_div_of_nonneg_right (hab (Sum.inl y)) l0
    · rcases hr with hr | hr
      · exact Or.inl hr
      · refine Or.inr ⟨fun y => div_nonneg (hb (Sum.inr y)) m0,
          fun y => a (Sum.inr y) / m, hr, fun y => ?_⟩
        exact div_le_div_of_nonneg_right (hab (Sum.inr y)) m0
  ofLot {C _ γ S b} hγ h := by
    choose a ha hab using fun c => (h c).2
    exact ⟨fun w => (h w.1).1 w.2, fun w => a w.1 w.2, hA.ofLot hγ ha,
      fun w => hab w.1 w.2⟩

/-- Weight sums are monotone in nonnegative weights when `1 + ρ` is nonnegative. -/
theorem weightSum_mono_of_le (hρ : 0 ≤ ρ) (s : ℝ) {S : Situation} (hS : S.Ok)
    {a b : S.Out → ℝ} (ha : ∀ y, 0 ≤ a y) (hab : ∀ y, a y ≤ b y) :
    weightSum ρ s S a ≤ weightSum ρ s S b := by
  refine Finset.sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (ha y) (hab y) (by linarith))
    (lossWeight_pos ρ s hS y).le

/-- Upward closure does not change the loss of a weight rule. -/
theorem WeightRule.weightLoss_upWeights (hA : WeightRule A) (hρ : 0 ≤ ρ) (s : ℝ)
    {S : Situation} (hS : S.Ok) :
    weightLoss (UpWeights A) ρ s S = weightLoss A ρ s S := by
  have hUp := hA.upWeights
  apply le_antisymm
  · refine hA.le_loss hS fun b hb => ?_
    exact hUp.loss_le hS (hA.mem_upWeights hb)
  · refine hUp.le_loss hS fun b hb => ?_
    obtain ⟨_, a, ha, hab⟩ := hb
    exact (hA.loss_le hS ha).trans
      (weightSum_mono_of_le hρ s hS (hA.nonneg ha) hab)

/-- Upward closure does not change the power of a weight rule. -/
theorem WeightRule.weightPower_upWeights (hA : WeightRule A) (hρ : 0 ≤ ρ) (s : ℝ)
    {S : Situation} (hS : S.Ok) :
    weightPower (UpWeights A) ρ s S = weightPower A ρ s S := by
  unfold weightPower
  rw [hA.weightLoss_upWeights hρ s hS]

/-- Every metric arising from a weight rule has an upward-closed representative with the same
values on valid situations. -/
theorem WeightRule.exists_upWeights_onlyPossibleMetric {β s : ℝ} (hA : WeightRule A)
    (hβ : β < 0) (hs : 0 ≤ s) :
    ∃ B : ∀ S : Situation, (S.Out → ℝ) → Prop, WeightRule B ∧
      OnlyPossibleMetric β s (weightPower B (-β) s) ∧
      ∀ {S : Situation}, S.Ok → weightPower B (-β) s S = weightPower A (-β) s S := by
  refine ⟨UpWeights A, hA.upWeights, hA.upWeights.onlyPossibleMetric hβ hs, ?_⟩
  intro S hS
  exact hA.weightPower_upWeights (neg_nonneg.2 hβ.le) s hS

end GoalFree

end SafeAgents
