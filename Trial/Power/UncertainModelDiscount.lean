import Trial.Power.UncertainLearning

/-!
# Uncertain models with model-dependent waits

The discount in `TimeRule` may depend on the model.  The aggregate rule then has
two normalized beliefs: one for the undiscounted present contribution and one for
each discounted transition.  Zero-mass contributions are handled by the same
zero convention as `beliefAfter`.
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

variable {M S : Type} [Fintype M] [Fintype S]

/-- The total prior mass that survives the present wait without a transition. -/
noncomputable def survivalMass (p : M → ℝ) (a : M → S → ℝ) (s : S) : ℝ :=
  ∑ m, p m * (1 - a m s)

/-- The belief conditional on surviving the present wait without a transition.
If `survivalMass` is zero, this is the zero function. -/
noncomputable def survivalBelief (p : M → ℝ) (a : M → S → ℝ) (s : S) : M → ℝ :=
  fun m => p m * (1 - a m s) / survivalMass p a s

/-- The probability of the next situation, including the model-dependent discount. -/
noncomputable def waitChance (p : M → ℝ) (a : M → S → ℝ) (T : M → S → S → ℝ)
    (s s' : S) : ℝ :=
  seenChance p (fun m t => a m s * T m s t) s'

/-- The belief after a next situation, with the model-dependent discount included
in the observation likelihood.  If `waitChance` is zero, this is the zero function. -/
noncomputable def waitBelief (p : M → ℝ) (a : M → S → ℝ) (T : M → S → S → ℝ)
    (s s' : S) : M → ℝ :=
  beliefAfter p (fun m t => a m s * T m s t) s'

/-- The discounted transition masses sum to the mean discount. -/
theorem sum_waitChance (p : M → ℝ) (a : M → S → ℝ) {T : M → S → S → ℝ}
    (hT : ∀ m s, IsLaw (T m s)) (s : S) :
    ∑ s', waitChance p a T s s' = ∑ m, p m * a m s := by
  unfold waitChance seenChance
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  change (∑ s', p m * (a m s * T m s s')) = p m * a m s
  calc
    ∑ s', p m * (a m s * T m s s') = (p m * a m s) * ∑ s', T m s s' := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s' _
      ring
    _ = p m * a m s := by rw [(hT m s).2, mul_one]

omit [Fintype S] in
/-- The surviving mass is one minus the mean discount. -/
theorem survivalMass_eq (p : M → ℝ) (a : M → S → ℝ)
    (hp : IsLaw p) (s : S) :
    survivalMass p a s = 1 - ∑ m, p m * a m s := by
  unfold survivalMass
  calc
    ∑ m, p m * (1 - a m s) = ∑ m, (p m - p m * a m s) := by
      apply sum_congr rfl
      intro m _
      ring
    _ = (∑ m, p m) - ∑ m, p m * a m s := by rw [sum_sub_distrib]
    _ = 1 - ∑ m, p m * a m s := by rw [hp.2]

variable {H : Type} [Fintype H]

/-- **Long-term power on beliefs with model-dependent waits.**  In each model the
long-term powers obey `TimeRule` with that model's discount.  The aggregate rule
uses the survival belief for the present contribution and the discounted posterior
`waitBelief` for each next situation.  No nonzero-denominator hypothesis is needed:
zero-mass terms vanish, consistently with `beliefAfter`.
-/
theorem beliefs_timeRule_modelDiscount {η : ℝ} (hη : η ≠ 0) (κ ξ : ℝ)
    (a : M → S → ℝ) (ha₀ : ∀ m s, 0 ≤ a m s) (ha₁ : ∀ m s, a m s ≤ 1)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s))
    (w : H → ℝ) (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule η κ (a m) (T m) (fun s => levelP ξ w (I m s)) (L m))
    {p : M → ℝ} (hp : IsLaw p) (s : S) :
    lowOf η (levelP η p fun m => L m s) =
      κ * survivalMass p a s *
          lowOf η (levelP η (survivalBelief p a s) fun m => levelP ξ w (I m s)) +
        ∑ s', waitChance p a T s s' *
          lowOf η (levelP η (waitBelief p a T s s') fun m => L m s') := by
  have one : ∀ {q : M → ℝ}, IsLaw q → 0 < ∑ m, q m := fun hq => by
    rw [hq.2]
    exact one_pos
  rw [lowOf_levelP hη hp.1 (one hp),
    sum_congr rfl fun m _ => by rw [h m s]]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · by_cases hB : survivalMass p a s = 0
    · rw [hB]
      simp only [mul_zero, zero_mul]
      apply sum_eq_zero
      intro m _
      have hB' : (∑ m, p m * (1 - a m s)) = 0 := hB
      have h0 : p m * (1 - a m s) = 0 :=
        (sum_eq_zero_iff_of_nonneg fun k _ =>
          mul_nonneg (hp.1 k) (sub_nonneg.2 (ha₁ k s))).1 hB' m (mem_univ m)
      calc
        p m * (κ * (1 - a m s) * lowOf η (levelP ξ w (I m s))) =
            (κ * lowOf η (levelP ξ w (I m s))) * (p m * (1 - a m s)) := by ring
        _ = 0 := by rw [h0, mul_zero]
    · have hB0 : 0 ≤ survivalMass p a s := by
        unfold survivalMass
        exact sum_nonneg fun m _ =>
          mul_nonneg (hp.1 m) (sub_nonneg.2 (ha₁ m s))
      have hp0 : IsLaw (survivalBelief p a s) := by
        refine ⟨fun m => div_nonneg
          (mul_nonneg (hp.1 m) (sub_nonneg.2 (ha₁ m s))) hB0, ?_⟩
        unfold survivalBelief
        rw [← sum_div]
        exact div_self hB
      rw [lowOf_levelP hη hp0.1 (one hp0)]
      simp only [mul_sum]
      apply sum_congr rfl
      intro m _
      unfold survivalBelief
      field_simp [hB]
  · have e : ∀ s', waitChance p a T s s' *
        lowOf η (levelP η (waitBelief p a T s s') fun m => L m s') =
        ∑ m, p m * (a m s * T m s s') * lowOf η (L m s') := by
      intro s'
      change seenChance p (fun m t => a m s * T m s t) s' *
        lowOf η (levelP η (beliefAfter p (fun m t => a m s * T m s t) s')
          fun m => L m s') = _
      by_cases h0 : seenChance p (fun m t => a m s * T m s t) s' = 0
      · rw [← seen_mul_after hp.1
          (fun m k => mul_nonneg (ha₀ m s) ((hT m s).1 k)), h0, zero_mul, zero_mul]
      · have hq := beliefAfter_law hp.1
          (fun m k => mul_nonneg (ha₀ m s) ((hT m s).1 k)) h0
        rw [lowOf_levelP hη hq.1 (one hq), seen_mul_after hp.1
          (fun m k => mul_nonneg (ha₀ m s) ((hT m s).1 k))]
    rw [sum_congr rfl fun s' _ => e s', sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun s' _ => by ring

omit [Fintype S] in
/-- For a model-independent discount, the surviving mass is just `1 - a s`. -/
theorem survivalMass_constant (p : M → ℝ) (a : S → ℝ) (hp : IsLaw p) (s : S) :
    survivalMass p (fun _ => a) s = 1 - a s := by
  rw [survivalMass_eq p _ hp s, ← sum_mul, hp.2, one_mul]

/-- **The model-dependent rule reduces to `beliefs_timeRule` for a common discount.**
The bounds on `a` are the same lawful-discount hypotheses as in the general theorem.
-/
theorem beliefs_timeRule_modelDiscount_constant {η : ℝ} (hη : η ≠ 0) (κ ξ : ℝ)
    (a : S → ℝ) (ha₀ : ∀ s, 0 ≤ a s) (ha₁ : ∀ s, a s ≤ 1)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s))
    (w : H → ℝ) (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule η κ a (T m) (fun s => levelP ξ w (I m s)) (L m))
    {p : M → ℝ} (hp : IsLaw p) (s : S) :
    lowOf η (levelP η p fun m => L m s) =
      κ * (1 - a s) * lowOf η (modelsLast η ξ w M p fun m => I m s) +
        a s * ∑ s', seenChance p (fun m => T m s) s' *
          lowOf η (levelP η (beliefAfter p (fun m => T m s) s') fun m => L m s') := by
  have one : ∀ {q : M → ℝ}, IsLaw q → 0 < ∑ m, q m := fun hq => by
    rw [hq.2]
    exact one_pos
  calc
    lowOf η (levelP η p fun m => L m s) =
        κ * survivalMass p (fun _ => a) s *
            lowOf η (levelP η (survivalBelief p (fun _ => a) s)
              fun m => levelP ξ w (I m s)) +
          ∑ s', waitChance p (fun _ => a) T s s' *
            lowOf η (levelP η (waitBelief p (fun _ => a) T s s') fun m => L m s') :=
      beliefs_timeRule_modelDiscount hη κ ξ (fun _ => a) (fun _ => ha₀) (fun _ => ha₁)
        hT w I L h hp s
    _ = _ := by
      rw [survivalMass_constant p a hp s]
      congr 1
      · by_cases ha : a s = 1
        · rw [ha]
          norm_num
        · have hB : (1 : ℝ) - a s ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
          have hp0 : survivalBelief p (fun _ => a) s = p := by
            funext m
            unfold survivalBelief
            rw [survivalMass_constant p a hp s]
            field_simp [hB]
          rw [hp0]
          rfl
      · have eNew : ∀ s', waitChance p (fun _ => a) T s s' *
            lowOf η (levelP η (waitBelief p (fun _ => a) T s s') fun m => L m s') =
            ∑ m, p m * (a s * T m s s') * lowOf η (L m s') := by
          intro s'
          change seenChance p (fun m t => a s * T m s t) s' *
            lowOf η (levelP η (beliefAfter p (fun m t => a s * T m s t) s')
              fun m => L m s') = _
          by_cases h0 : seenChance p (fun m t => a s * T m s t) s' = 0
          · rw [← seen_mul_after hp.1
              (fun m k => mul_nonneg (ha₀ s) ((hT m s).1 k)), h0, zero_mul, zero_mul]
          · have hq := beliefAfter_law hp.1
              (fun m k => mul_nonneg (ha₀ s) ((hT m s).1 k)) h0
            rw [lowOf_levelP hη hq.1 (one hq), seen_mul_after hp.1
              (fun m k => mul_nonneg (ha₀ s) ((hT m s).1 k))]
        have eOld : ∀ s', seenChance p (fun m => T m s) s' *
            lowOf η (levelP η (beliefAfter p (fun m => T m s) s') fun m => L m s') =
            ∑ m, p m * T m s s' * lowOf η (L m s') := by
          intro s'
          by_cases h0 : seenChance p (fun m => T m s) s' = 0
          · rw [← seen_mul_after hp.1 (fun m k => (hT m s).1 k), h0, zero_mul, zero_mul]
          · have hq := beliefAfter_law hp.1 (fun m k => (hT m s).1 k) h0
            rw [lowOf_levelP hη hq.1 (one hq),
              seen_mul_after hp.1 (fun m k => (hT m s).1 k)]
        rw [sum_congr rfl fun s' _ => eNew s', sum_congr rfl fun s' _ => eOld s', mul_sum]
        apply sum_congr rfl
        intro s' _
        rw [mul_sum]
        apply sum_congr rfl
        intro m _
        ring

/-! ### A numeric counterexample to the old common-discount conclusion -/

namespace ModelDiscountCounterexample

/-- A power whose order-one powerlessness is the given positive number. -/
noncomputable def powerOfLow (x : ℝ) : ℝ := levelL 1 x

/-- Two equally likely models. -/
noncomputable def p : Bool → ℝ := fun _ => 1 / 2

/-- At the initial situation `false`, the discounts are 0 and 1. -/
noncomputable def a : Bool → Bool → ℝ
  | false, false => 0
  | true, false => 1
  | _, true => 1

/-- From `false` both models move to `true`; at `true` they stay there. -/
noncomputable def T : Bool → Bool → Bool → ℝ
  | _, false, false => 0
  | _, false, true => 1
  | _, true, false => 0
  | _, true, true => 1

/-- One person of weight one. -/
noncomputable def w : Unit → ℝ := fun _ => 1

/-- Present powerlessness 16 in model `false` and 1 in model `true`. -/
noncomputable def I : Bool → Bool → Unit → ℝ :=
  fun m _ _ => powerOfLow (if m = false then 16 else 1)

/-- Current powerlessness 16 in both models; next powerlessness 1 and 16. -/
noncomputable def L : Bool → Bool → ℝ
  | _, false => powerOfLow 16
  | false, true => powerOfLow 1
  | true, true => powerOfLow 16

lemma lowOf_powerOfLow {x : ℝ} (hx : 0 < x) : lowOf 1 (powerOfLow x) = x :=
  lowOf_levelL one_ne_zero hx

theorem p_law : IsLaw p := by
  refine ⟨fun _ => by norm_num [p], ?_⟩
  rw [Fintype.sum_bool]
  norm_num [p]

theorem T_law : ∀ m s, IsLaw (T m s) := by
  intro m s
  cases m <;> cases s <;>
    refine ⟨fun s' => by cases s' <;> norm_num [T], ?_⟩ <;>
    rw [Fintype.sum_bool] <;> norm_num [T]

theorem a_bounds : (∀ m s, 0 ≤ a m s) ∧ (∀ m s, a m s ≤ 1) := by
  constructor <;> intro m s <;> cases m <;> cases s <;> norm_num [a]

lemma lowOf_L (m s : Bool) : lowOf 1 (L m s) =
    if s = false then 16 else if m = false then 1 else 16 := by
  cases m <;> cases s <;> norm_num [L, powerOfLow, lowOf_levelL one_ne_zero]

lemma lowOf_present (m s : Bool) : lowOf 1 (levelP 1 w (I m s)) =
    if m = false then 16 else 1 := by
  rw [lowOf_levelP one_ne_zero (fun _ => by norm_num [w]) (by norm_num [w])]
  cases m <;> norm_num [w, I, powerOfLow, lowOf_levelL one_ne_zero]

/-- All four model/situation equations hold. -/
theorem timeRule : ∀ m, TimeRule 1 1 (a m) (T m)
    (fun s => levelP 1 w (I m s)) (L m) := by
  intro m s
  simp only [lowOf_L, lowOf_present]
  cases m <;> cases s <;> norm_num [a, T, Fintype.sum_bool]

lemma aggregate_L : lowOf 1 (levelP 1 p fun m => L m false) = 16 := by
  rw [lowOf_levelP one_ne_zero p_law.1 (by rw [p_law.2]; exact one_pos)]
  norm_num [p, lowOf_L, Fintype.sum_bool]

lemma present_modelsLast :
    lowOf 1 (modelsLast 1 1 w Bool p fun m => I m false) = 17 / 2 := by
  rw [lowOf_modelsLast one_ne_zero 1 w p_law]
  norm_num [p, lowOf_present, Fintype.sum_bool]

lemma old_transition :
    ∑ s', seenChance p (fun m => T m false) s' *
      lowOf 1 (levelP 1 (beliefAfter p (fun m => T m false) s') fun m => L m s') =
      17 / 2 := by
  have one : ∀ {q : Bool → ℝ}, IsLaw q → 0 < ∑ m, q m := fun hq => by
    rw [hq.2]
    exact one_pos
  have e : ∀ s', seenChance p (fun m => T m false) s' *
      lowOf 1 (levelP 1 (beliefAfter p (fun m => T m false) s') fun m => L m s') =
      ∑ m, p m * T m false s' * lowOf 1 (L m s') := by
    intro s'
    by_cases h0 : seenChance p (fun m => T m false) s' = 0
    · rw [← seen_mul_after p_law.1 (fun m k => (T_law m false).1 k), h0, zero_mul, zero_mul]
    · have hq := beliefAfter_law p_law.1 (fun m k => (T_law m false).1 k) h0
      rw [lowOf_levelP one_ne_zero hq.1 (one hq),
        seen_mul_after p_law.1 (fun m k => (T_law m false).1 k)]
  rw [sum_congr rfl fun s' _ => e s']
  norm_num [p, T, lowOf_L, Fintype.sum_bool]

/-- The old conclusion fails for **every** common discount `c`, not merely for
the mean model-dependent discount. -/
theorem old_rule_fails (c : ℝ) :
    lowOf 1 (levelP 1 p fun m => L m false) ≠
      1 * (1 - c) * lowOf 1 (modelsLast 1 1 w Bool p fun m => I m false) +
        c * ∑ s', seenChance p (fun m => T m false) s' *
          lowOf 1 (levelP 1 (beliefAfter p (fun m => T m false) s') fun m => L m s') := by
  rw [aggregate_L, present_modelsLast, old_transition]
  ring_nf
  norm_num

/-- The new normalization constants in the example are `B = 1/2`, `A = 1/2`,
`W false = 0`, and `W true = 1/2`. -/
theorem normalization_constants :
    survivalMass p a false = 1 / 2 ∧
      (∑ m, p m * a m false) = 1 / 2 ∧
      waitChance p a T false false = 0 ∧
      waitChance p a T false true = 1 / 2 := by
  norm_num [survivalMass, waitChance, seenChance, p, a, T, Fintype.sum_bool]

end ModelDiscountCounterexample

end Uncertain

end SafeAgents
