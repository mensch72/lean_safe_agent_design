import Trial.GoalFree.OnlyPossibleOther

/-!
# Normalising the delay rate of an only-possible metric

Multiplying every delay in a situation by a nonnegative factor preserves all the axioms.
It leaves the order `β` unchanged and multiplies the delay rate by the same factor. Thus every
metric with positive delay rate has a normalised form with delay rate `1`, and conversely. The
order and the delay rate of a fixed metric are also unique, so these parameters cannot be changed
merely by choosing another description of the same function.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β β' s s' a : ℝ}

/-- Multiply all delays in a situation by `a`, leaving its outcomes, plans and volumes unchanged. -/
def Situation.timeScale (S : Situation) (a : ℝ) : Situation where
  Out := S.Out
  menu := S.menu
  vol := S.vol
  delay := fun y => a * S.delay y

/-- Delay scaling preserves the laws of a situation when its factor is nonnegative. -/
theorem Situation.Ok.timeScale {S : Situation} (hS : S.Ok) {a : ℝ} (ha : 0 ≤ a) :
    (S.timeScale a).Ok :=
  ⟨hS.menu, hS.vol, fun y => mul_nonneg ha (hS.delay y)⟩

@[simp] theorem Situation.timeScale_sure (v d a : ℝ) :
    (sure v d).timeScale a = sure v (a * d) := by
  unfold Situation.timeScale sure
  congr 1

@[simp] theorem Situation.timeScale_noise {S : Situation} {Ω : Type} [Fintype Ω]
    (κ : S.Out → Ω → ℝ) (d : Ω → ℝ) (a : ℝ) :
    (S.noise κ d).timeScale a = (S.timeScale a).noise κ (fun z => a * d z) := by
  rfl

@[simp] theorem Situation.timeScale_idle {S : Situation} {Ω : Type} [Fintype Ω]
    (v d : Ω → ℝ) (a : ℝ) :
    (S.idle v d).timeScale a = (S.timeScale a).idle v (fun z => a * d z) := by
  unfold Situation.timeScale Situation.idle
  congr 1
  exact funext fun z => by cases z <;> rfl

@[simp] theorem Situation.timeScale_andThen (S T : Situation) (a : ℝ) :
    (S.andThen T).timeScale a = (S.timeScale a).andThen (T.timeScale a) := by
  unfold Situation.timeScale Situation.andThen
  congr 1
  exact funext fun z => by ring

@[simp] theorem Situation.timeScale_lot {C : Type} [Fintype C]
    (γ : C → ℝ) (S : C → Situation) (a : ℝ) :
    (lot γ S).timeScale a = lot γ (fun c => (S c).timeScale a) := by
  rfl

@[simp] theorem Situation.timeScale_choice (S T : Situation) (a : ℝ) :
    (S.choice T).timeScale a = (S.timeScale a).choice (T.timeScale a) := by
  unfold Situation.timeScale Situation.choice
  congr 1
  exact funext fun z => by cases z <;> rfl

@[simp] theorem Situation.timeScale_one (S : Situation) : S.timeScale 1 = S := by
  unfold Situation.timeScale
  congr 1
  exact funext fun y => one_mul (S.delay y)

@[simp] theorem Situation.timeScale_timeScale (S : Situation) (a b : ℝ) :
    (S.timeScale a).timeScale b = S.timeScale (b * a) := by
  unfold Situation.timeScale
  congr 1
  exact funext fun y => by ring

/-- Delay scaling preserves every only-possible metric axiom. The order is unchanged and the
rate of the delays is multiplied by the scaling factor. -/
theorem OnlyPossibleMetric.timeScale (h : OnlyPossibleMetric β s X) (hβ : β < 0)
    {a : ℝ} (ha : 0 ≤ a) :
    OnlyPossibleMetric β (a * s) (fun S => X (S.timeScale a)) where
  options :=
    { unsteered := by
        intro S Ω _ κ d hS hκ hr hd
        change X ((S.noise κ d).timeScale a) ≤ X (S.timeScale a)
        rw [Situation.timeScale_noise]
        exact h.options.unsteered (S.timeScale a) Ω κ (fun z => a * d z)
          (hS.timeScale ha) hκ hr fun y z hyz =>
            mul_le_mul_of_nonneg_left (hd y z hyz) ha
      morePlans := by
        intro Ω _ v d M L hv hd hM hL hML
        change X ⟨Ω, M, v, fun y => a * d y⟩ ≤ X ⟨Ω, L, v, fun y => a * d y⟩
        exact h.options.morePlans Ω v (fun y => a * d y) M L hv
          (fun y => mul_nonneg ha (hd y)) hM hL hML
      outOfReach := by
        intro S Ω _ v d hS hv hd
        change X ((S.idle v d).timeScale a) = X (S.timeScale a)
        rw [Situation.timeScale_idle]
        exact h.options.outOfReach (S.timeScale a) Ω v (fun z => a * d z)
          (hS.timeScale ha) hv fun z => mul_nonneg ha (hd z)
      oneAfterOther := by
        intro S T hS hT
        change X ((S.andThen T).timeScale a) = X (S.timeScale a) + X (T.timeScale a)
        rw [Situation.timeScale_andThen]
        exact h.options.oneAfterOther _ _ (hS.timeScale ha) (hT.timeScale ha)
      optionsAdd := by
        intro S T hS hT
        change (2 : ℝ) ^ X ((S.choice T).timeScale a) =
          2 ^ X (S.timeScale a) + 2 ^ X (T.timeScale a)
        rw [Situation.timeScale_choice]
        exact h.options.optionsAdd _ _ (hS.timeScale ha) (hT.timeScale ha) }
  mean := by
    intro C _ γ S hγ hγ1 hS
    change (2 : ℝ) ^ (β * X ((lot γ S).timeScale a)) =
      ∑ c, γ c * 2 ^ (β * X ((S c).timeScale a))
    rw [Situation.timeScale_lot]
    exact h.mean C γ (fun c => (S c).timeScale a) hγ hγ1 fun c => (hS c).timeScale ha
  possible := by
    intro S L hS hL hp
    change X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, fun y => a * S.delay y⟩ = X (S.timeScale a)
    exact h.possible (S.timeScale a) L (hS.timeScale ha) hL hp
  late := by
    change X (sure 1 (a * 1)) = -(a * s)
    rw [(h.form hβ).sure one_pos (mul_nonneg ha zero_le_one)]
    simp only [Real.logb_one, mul_zero, neg_zero, zero_sub, mul_one]
    ring

/-- A positive delay rate can be normalised to `1` by rescaling time. -/
theorem OnlyPossibleMetric.normalize_rate (h : OnlyPossibleMetric β s X) (hβ : β < 0)
    (hs : 0 < s) : OnlyPossibleMetric β 1 (fun S => X (S.timeScale (1 / s))) := by
  have H := h.timeScale hβ (a := 1 / s) (by positivity)
  rwa [one_div_mul_cancel hs.ne'] at H

/-- Every nonnegative delay rate is obtained from the normalised rate `1` by rescaling time. -/
theorem OnlyPossibleMetric.denormalize_rate (h : OnlyPossibleMetric β 1 X) (hβ : β < 0)
    {s : ℝ} (hs : 0 ≤ s) : OnlyPossibleMetric β s (fun S => X (S.timeScale s)) := by
  have H := h.timeScale hβ hs
  rwa [mul_one] at H

/-- For positive `s`, classification at delay rate `s` is exactly classification at rate `1`,
under the explicit time-rescaling bijection. -/
theorem onlyPossibleMetric_normalize_rate_iff (hβ : β < 0) {s : ℝ} (hs : 0 < s)
    (X : Situation → ℝ) :
    OnlyPossibleMetric β s X ↔
      OnlyPossibleMetric β 1 (fun S => X (S.timeScale (1 / s))) := by
  constructor
  · exact fun h => h.normalize_rate hβ hs
  · intro H
    have D := H.denormalize_rate hβ hs.le
    change OnlyPossibleMetric β s (fun S => X ((S.timeScale s).timeScale (1 / s))) at D
    have e : (fun S => X ((S.timeScale s).timeScale (1 / s))) = X := by
      funext S
      rw [Situation.timeScale_timeScale, one_div_mul_cancel hs.ne', Situation.timeScale_one]
    rwa [e] at D

/-- The nonzero order of the seen-lot mean is intrinsic to a fixed metric. -/
theorem OnlyPossibleMetric.order_unique (h : OnlyPossibleMetric β s X)
    (h' : OnlyPossibleMetric β' s' X) (hβ : β ≠ 0) (hβ' : β' ≠ 0) : β = β' :=
  same_order (h.options.shared (seenLot_of_order hβ h.mean)) h.options.optionsAdd
    hβ hβ' h.mean h'.mean

/-- The delay rate is intrinsic to a fixed metric. -/
theorem OnlyPossibleMetric.rate_unique (h : OnlyPossibleMetric β s X)
    (h' : OnlyPossibleMetric β' s' X) : s = s' :=
  neg_injective (h.late.symm.trans h'.late)

/-- Both parameters of an only-possible metric are unique when the two orders are nonzero. -/
theorem OnlyPossibleMetric.parameters_unique (h : OnlyPossibleMetric β s X)
    (h' : OnlyPossibleMetric β' s' X) (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    β = β' ∧ s = s' :=
  ⟨h.order_unique h' hβ hβ', h.rate_unique h'⟩

/-- The weighted sum transforms by multiplying the delay rate when all delays are scaled. -/
theorem weightSum_timeScale (ρ s a : ℝ) (S : Situation) (b : S.Out → ℝ) :
    weightSum ρ s (S.timeScale a) b = weightSum ρ (a * s) S b := by
  unfold weightSum lossWeight Situation.timeScale
  apply Finset.sum_congr rfl
  intro y _
  rw [show ρ * (s * (a * S.delay y)) = ρ * ((a * s) * S.delay y) by ring]

/-- For a weight rule whose admissible weights do not depend on delays, the loss transforms by
multiplying the delay rate. -/
theorem WeightRule.weightLoss_timeScale
    {A : ∀ S : Situation, (S.Out → ℝ) → Prop} (hA : WeightRule A)
    {S : Situation} (hS : S.Ok) {a : ℝ} (ha : 0 ≤ a) (ρ s : ℝ)
    (hdelay : ∀ (b : S.Out → ℝ), A (S.timeScale a) b ↔ A S b) :
    weightLoss A ρ s (S.timeScale a) = weightLoss A ρ (a * s) S := by
  apply le_antisymm
  · apply hA.le_loss hS
    intro b hb
    have hb' : A (S.timeScale a) b := (hdelay b).2 hb
    exact (hA.loss_le (hS.timeScale ha) hb').trans_eq (weightSum_timeScale ρ s a S b)
  · apply hA.le_loss (hS.timeScale ha)
    intro b hb
    have hb' : A S b := (hdelay b).1 hb
    exact (hA.loss_le hS hb').trans_eq (weightSum_timeScale ρ s a S b).symm

/-- For a delay-independent weight rule, the power transforms by multiplying the delay rate. -/
theorem WeightRule.weightPower_timeScale
    {A : ∀ S : Situation, (S.Out → ℝ) → Prop} (hA : WeightRule A)
    {S : Situation} (hS : S.Ok) {a : ℝ} (ha : 0 ≤ a) (ρ s : ℝ)
    (hdelay : ∀ (b : S.Out → ℝ), A (S.timeScale a) b ↔ A S b) :
    weightPower A ρ s (S.timeScale a) = weightPower A ρ (a * s) S := by
  unfold weightPower
  rw [hA.weightLoss_timeScale hS ha ρ s hdelay]

/-- The least endpoint multiplies its delay rate under time scaling. -/
theorem leastPossible_timeScale (β s a : ℝ) {S : Situation} (hS : S.Ok) (ha : 0 ≤ a) :
    leastPossible β s (S.timeScale a) = leastPossible β (a * s) S := by
  unfold leastPossible
  exact planWeights_rule.weightPower_timeScale hS ha (-β) s fun b => Iff.rfl

/-- The greatest endpoint multiplies its delay rate under time scaling. -/
theorem mostPossible_timeScale (β s a : ℝ) {S : Situation} (hS : S.Ok) (ha : 0 ≤ a) :
    mostPossible β s (S.timeScale a) = mostPossible β (a * s) S := by
  unfold mostPossible
  exact blockWeights_rule.weightPower_timeScale hS ha (-β) s fun b => Iff.rfl

/-- Every member of the first known family multiplies its delay rate under time scaling. -/
theorem betweenPossible_timeScale {p : ℝ} (hp : 1 ≤ p) (β s a : ℝ)
    {S : Situation} (hS : S.Ok) (ha : 0 ≤ a) :
    betweenPossible p β s (S.timeScale a) = betweenPossible p β (a * s) S := by
  unfold betweenPossible
  exact (costWeights_rule hp).weightPower_timeScale hS ha (-β) s fun b => Iff.rfl

/-- Every member of the second known family multiplies its delay rate under time scaling. -/
theorem mixedPossible_timeScale {q : ℝ} (hq : 1 ≤ q) (β s a : ℝ)
    {S : Situation} (hS : S.Ok) (ha : 0 ≤ a) :
    mixedPossible q β s (S.timeScale a) = mixedPossible q β (a * s) S := by
  unfold mixedPossible
  exact (blockWeights_rule.mixed hq).weightPower_timeScale hS ha (-β) s fun b => Iff.rfl

end GoalFree

end SafeAgents
