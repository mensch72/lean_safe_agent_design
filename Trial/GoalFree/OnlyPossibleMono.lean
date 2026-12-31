import Trial.GoalFree.OnlyPossibleMixedEndpoint

/-!
# Parameter monotonicity of the mixed only-possible family

For `0 < q ≤ r`, finite power-sum monotonicity shows that every order-`r`
root block weight is also an order-`q` root block weight.  Consequently the
mixed metrics are antitone in their exponent.
-/

namespace SafeAgents

namespace GoalFree

/-- Root block weights are antitone in the exponent: if `0 < q ≤ r`, every
order-`r` root block weight is an order-`q` root block weight. -/
theorem rootWeights_block_of_le {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r)
    {S : Situation} {d : S.Out → ℝ}
    (hd : d ∈ RootWeights BlockWeights r S) :
    d ∈ RootWeights BlockWeights q S := by
  have hr : 0 < r := hq.trans_le hqr
  refine ⟨hd.1, fun y => Real.rpow_nonneg (hd.1 y) _, ?_⟩
  intro C hC
  have hCr : 1 ≤ ∑ y ∈ C, d y ^ r := hd.2.2 C hC
  have ht0 : 0 < q / r := div_pos hq hr
  have ht1 : q / r ≤ 1 := (div_le_one hr).2 hqr
  have hsum := rpow_sum_le_sum C (f := fun y => d y ^ r)
    (fun y => Real.rpow_nonneg (hd.1 y) r) ht0 ht1
  have hone : (1 : ℝ) ≤ (∑ y ∈ C, d y ^ r) ^ (q / r) :=
    Real.one_le_rpow hCr ht0.le
  refine hone.trans (hsum.trans_eq ?_)
  apply Finset.sum_congr rfl
  intro y _
  rw [← Real.rpow_mul (hd.1 y)]
  congr 1
  field_simp

/-- The mixed block-weight rules are antitone in the exponent. -/
theorem mixedWeights_block_of_le {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r)
    {S : Situation} {b : S.Out → ℝ}
    (h : MixedWeights BlockWeights r S b) :
    MixedWeights BlockWeights q S b := by
  obtain ⟨d, hd, hdb⟩ := h
  refine ⟨d, ?_, hdb⟩
  exact convexHull_mono (fun d hd => rootWeights_block_of_le hq hqr hd) hd

/-- The 0--1 incidence vector of a plan is a root block weight at every
positive exponent. -/
theorem rootWeights_block_plan {q : ℝ} (hq : 0 < q) {S : Situation} (i : S.menu.Opt) :
    (fun y => if S.menu.law i y = 0 then (0 : ℝ) else 1) ∈
      RootWeights BlockWeights q S := by
  refine ⟨fun y => by
    change 0 ≤ if S.menu.law i y = 0 then (0 : ℝ) else 1
    split_ifs <;> norm_num, ?_⟩
  have hpow : (fun y => (if S.menu.law i y = 0 then (0 : ℝ) else 1) ^ q) =
      (fun y => if S.menu.law i y = 0 then (0 : ℝ) else 1) := by
    funext y
    split_ifs <;> simp [Real.zero_rpow hq.ne']
  rw [hpow]
  refine ⟨fun y => by
    change 0 ≤ if S.menu.law i y = 0 then (0 : ℝ) else 1
    split_ifs <;> norm_num, fun C hC => ?_⟩
  obtain ⟨y, hyC, hy⟩ := hC i
  simpa [hy] using (Finset.single_le_sum
    (f := fun z => if S.menu.law i z = 0 then (0 : ℝ) else 1)
    (fun z _ => by split_ifs <;> norm_num) hyC)

/-- Every plan-admissible weight is mixed block-admissible at every positive
exponent: draw the same plan and take the corresponding convex mean of its
0--1 incidence vector. -/
theorem planWeights_mixedWeights_block {q : ℝ} (hq : 0 < q)
    {S : Situation} {b : S.Out → ℝ} (h : PlanWeights S b) :
    MixedWeights BlockWeights q S b := by
  obtain ⟨p, hp, hb⟩ := h
  let z : S.menu.Opt → S.Out → ℝ := fun i y =>
    if S.menu.law i y = 0 then 0 else 1
  let d : S.Out → ℝ := fun y => ∑ i, if S.menu.law i y = 0 then 0 else p i
  refine ⟨d, ?_, hb⟩
  have hmem : Finset.univ.centerMass p z ∈
      convexHull ℝ (RootWeights BlockWeights q S) :=
    Finset.centerMass_mem_convexHull Finset.univ (fun i _ => hp.1 i)
      (by rw [hp.2]; exact zero_lt_one) (fun i _ => by
        dsimp [z]
        exact rootWeights_block_plan hq i)
  have hd : d = Finset.univ.centerMass p z := by
    rw [Finset.centerMass_eq_of_sum_1 Finset.univ z hp.2]
    funext y
    simp only [d, z, Finset.sum_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : S.menu.law i y = 0 <;> simp [hi]
  rw [hd]
  exact hmem

/-- Plan weights give the lower power bound for every mixed block rule. -/
theorem weightPower_plan_le_mixedWeights_block {q ρ : ℝ} (hq : 1 ≤ q)
    (hρ : 0 < ρ) (s : ℝ) {S : Situation} (hS : S.Ok) :
    weightPower PlanWeights ρ s S ≤ weightPower (MixedWeights BlockWeights q) ρ s S := by
  have h := planWeights_rule.power_ge (blockWeights_rule.mixed hq) hρ s hS
    (c := 1) one_pos (by
      intro b hb
      simp only [one_mul]
      exact planWeights_mixedWeights_block (one_pos.trans_le hq) hb)
  rwa [Real.logb_one, mul_zero, sub_zero] at h

/-- A situation-specific inclusion of mixed weights into plan weights gives
the reverse power bound. -/
theorem weightPower_mixedWeights_block_le_plan {q ρ : ℝ} (hq : 1 ≤ q)
    (hρ : 0 < ρ) (s : ℝ) {S : Situation} (hS : S.Ok)
    (h : ∀ {b : S.Out → ℝ}, MixedWeights BlockWeights q S b → PlanWeights S b) :
    weightPower (MixedWeights BlockWeights q) ρ s S ≤ weightPower PlanWeights ρ s S := by
  have H := (blockWeights_rule.mixed hq).power_ge planWeights_rule hρ s hS
    (c := 1) one_pos (by
      intro b hb
      simp only [one_mul]
      exact h hb)
  rwa [Real.logb_one, mul_zero, sub_zero] at H

/-- The powers of the mixed block-weight rules are antitone in the exponent. -/
theorem weightPower_mixedWeights_block_of_le {q r ρ : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r)
    (hρ : 0 < ρ) (s : ℝ) {S : Situation} (hS : S.Ok) :
    weightPower (MixedWeights BlockWeights r) ρ s S ≤
      weightPower (MixedWeights BlockWeights q) ρ s S := by
  have h := (blockWeights_rule.mixed (q := r) (hq.trans hqr)).power_ge
    (blockWeights_rule.mixed hq) hρ s hS (c := 1) one_pos (by
      intro b hb
      simp only [one_mul]
      exact mixedWeights_block_of_le (one_pos.trans_le hq) hqr hb)
  rwa [Real.logb_one, mul_zero, sub_zero] at h

/-- `mixedPossible` is antitone in its exponent on every valid situation. -/
theorem mixedPossible_of_le {q r : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r)
    {β : ℝ} (hβ : β < 0) (s : ℝ) {S : Situation} (hS : S.Ok) :
    mixedPossible r β s S ≤ mixedPossible q β s S := by
  exact weightPower_mixedWeights_block_of_le hq hqr (neg_pos.2 hβ) s hS

/-- Every member of the mixed family is bounded above by its order-one member,
which is `mostPossible`. -/
theorem mixedPossible_le_mostPossible {q : ℝ} (hq : 1 ≤ q)
    {β : ℝ} (hβ : β < 0) (s : ℝ) {S : Situation} (hS : S.Ok) :
    mixedPossible q β s S ≤ mostPossible β s S := by
  rw [← mixedPossible_one β s S]
  exact mixedPossible_of_le le_rfl hq hβ s hS

end GoalFree

end SafeAgents
