import Trial.GoalFree.OnlyPossiblePlanBlock
import Trial.GoalFree.OnlyPossibleValues

/-!
# Binary rigidity of the only-possible metrics

On a situation with at most two outcomes, plan-realizable weights and block weights coincide.
The reverse inclusion is proved explicitly: a non-blocking singleton supplies a plan avoiding its
outcome, and if neither singleton blocks, a mixture of the two avoiding plans realizes the weights.
Consequently the least and greatest only-possible metrics agree, and they are the only possible
value of any metric in the class on such a situation.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {S : Situation} {b : S.Out → ℝ}

/-- Plan-realizable weights are upward closed. -/
theorem PlanWeights.mono {b b' : S.Out → ℝ} (h : PlanWeights S b)
    (hbb : ∀ y, b y ≤ b' y) : PlanWeights S b' := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun y => (hb y).trans (hbb y)⟩

/-- The incidence weights of one deterministic plan are plan-realizable. -/
theorem planWeights_single (S : Situation) (i : S.menu.Opt) :
    PlanWeights S (fun y => if S.menu.law i y = 0 then 0 else 1) := by
  apply planWeights_of (K := Unit) (q := fun _ => 1) (φ := fun _ => i)
    ⟨fun _ => zero_le_one, by simp⟩
  intro y
  rw [Fintype.sum_unique]

/-- A singleton is a block precisely when every plan can reach its outcome. -/
theorem blocks_singleton_iff (S : Situation) (y : S.Out) :
    Blocks S {y} ↔ ∀ i, S.menu.law i y ≠ 0 := by
  simp [Blocks]

/-- If a singleton is not a block, some plan avoids its outcome. -/
theorem exists_plan_avoid_of_not_blocks_singleton {S : Situation} {y : S.Out}
    (h : ¬ Blocks S {y}) : ∃ i, S.menu.law i y = 0 := by
  rw [blocks_singleton_iff] at h
  push Not at h
  exact h

/-- **In at most two outcomes, block weights are exactly plan-realizable weights.** -/
theorem planWeights_iff_blockWeights_of_card_le_two (hS : S.Ok)
    (hcard : Fintype.card S.Out ≤ 2) {b : S.Out → ℝ} :
    PlanWeights S b ↔ BlockWeights S b := by
  constructor
  · exact planWeights_block hS
  · intro hb
    by_cases hone : Fintype.card S.Out ≤ 1
    · have hall : ∀ y z : S.Out, y = z := Fintype.card_le_one_iff.mp hone
      have hb1 : ∀ y, 1 ≤ b y := by
        intro y
        have hblock : Blocks S {y} := by
          intro i
          obtain ⟨z, hz⟩ := hS.exists_possible i
          refine ⟨y, Finset.mem_singleton_self _, ?_⟩
          rwa [hall z y] at hz
        simpa using hb.2 {y} hblock
      obtain ⟨i⟩ : Nonempty S.menu.Opt := S.menu.ne
      apply (planWeights_single S i).mono
      intro y
      split_ifs
      · exact hb.1 y
      · exact hb1 y
    · have htwo : Fintype.card S.Out = 2 := by omega
      let e := Fintype.equivFinOfCardEq htwo
      let x : S.Out := e.symm 0
      let y : S.Out := e.symm 1
      have hout : ∀ z : S.Out, z = x ∨ z = y := by
        intro z
        have hz : e z = 0 ∨ e z = 1 := by
          have hlt := (e z).isLt
          have hval : (e z).val = 0 ∨ (e z).val = 1 := by omega
          rcases hval with h | h
          · exact Or.inl (Fin.ext (by simpa using h))
          · exact Or.inr (Fin.ext (by simpa using h))
        rcases hz with hz | hz
        · exact Or.inl (e.injective (by simpa [x] using hz))
        · exact Or.inr (e.injective (by simpa [y] using hz))
      have hsum_eq : ∀ f : S.Out → ℝ, ∑ z, f z = f x + f y := by
        intro f
        calc
          ∑ z, f z = ∑ j : Fin 2, f (e.symm j) := by
            simpa using (e.sum_comp (fun j => f (e.symm j)))
          _ = f x + f y := by rw [Fin.sum_univ_two]
      have hsum : 1 ≤ b x + b y := by
        have h := hb.2 Finset.univ hS.blocks_univ
        change 1 ≤ ∑ z, b z at h
        rwa [hsum_eq] at h
      by_cases hx : Blocks S {x}
      · have hbx : 1 ≤ b x := by simpa using hb.2 {x} hx
        by_cases hy : Blocks S {y}
        · have hby : 1 ≤ b y := by simpa using hb.2 {y} hy
          obtain ⟨i⟩ : Nonempty S.menu.Opt := S.menu.ne
          apply (planWeights_single S i).mono
          intro z
          rcases hout z with rfl | rfl
          · split_ifs
            · exact hb.1 x
            · exact hbx
          · split_ifs
            · exact hb.1 y
            · exact hby
        · obtain ⟨j, hj⟩ := exists_plan_avoid_of_not_blocks_singleton hy
          apply (planWeights_single S j).mono
          intro z
          rcases hout z with rfl | rfl
          · split_ifs
            · exact hb.1 x
            · exact hbx
          · simpa [hj] using hb.1 y
      · obtain ⟨i, hi⟩ := exists_plan_avoid_of_not_blocks_singleton hx
        by_cases hy : Blocks S {y}
        · have hby : 1 ≤ b y := by simpa using hb.2 {y} hy
          apply (planWeights_single S i).mono
          intro z
          rcases hout z with rfl | rfl
          · simpa [hi] using hb.1 x
          · split_ifs
            · exact hb.1 y
            · exact hby
        · obtain ⟨j, hj⟩ := exists_plan_avoid_of_not_blocks_singleton hy
          let t : ℝ := max 0 (1 - b x)
          have ht0 : 0 ≤ t := le_max_left _ _
          have htx : 1 - b x ≤ t := le_max_right _ _
          have hty : t ≤ b y := by
            apply max_le
            · exact hb.1 y
            · linarith
          have ht1 : t ≤ 1 := by
            apply max_le
            · norm_num
            · linarith [hb.1 x]
          have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
          let q : Bool → ℝ := fun k => cond k (1 - t) t
          let φ : Bool → S.menu.Opt := fun k => cond k j i
          have hq : IsLaw q := by
            constructor
            · intro k
              cases k <;> simp [q, ht0, ht1']
            · rw [Fintype.sum_bool]
              simp [q]
          refine planWeights_of hq φ ?_
          intro z
          rw [Fintype.sum_bool]
          simp [φ, q]
          rcases hout z with rfl | rfl
          · simp only [hi, ↓reduceIte, add_zero]
            split_ifs
            · exact hb.1 x
            · linarith
          · simp only [hj, ↓reduceIte, zero_add]
            split_ifs
            · exact hb.1 y
            · exact hty

/-- **The two endpoint metrics coincide in at most two outcomes.** -/
theorem leastPossible_eq_mostPossible_of_card_le_two {β s : ℝ} (hβ : β < 0)
    (hS : S.Ok) (hcard : Fintype.card S.Out ≤ 2) :
    leastPossible β s S = mostPossible β s S := by
  apply le_antisymm
  · change weightPower PlanWeights (-β) s S ≤ weightPower BlockWeights (-β) s S
    have l := planWeights_rule.power_ge blockWeights_rule (neg_pos.2 hβ) s hS
      (c := 1) one_pos (fun b hb => by
        simp only [one_mul]
        exact planWeights_block hS hb)
    rwa [Real.logb_one, mul_zero, sub_zero] at l
  · change weightPower BlockWeights (-β) s S ≤ weightPower PlanWeights (-β) s S
    have l := blockWeights_rule.power_ge planWeights_rule (neg_pos.2 hβ) s hS
      (c := 1) one_pos (fun b hb => by
        simp only [one_mul]
        exact (planWeights_iff_blockWeights_of_card_le_two hS hcard).2 hb)
    rwa [Real.logb_one, mul_zero, sub_zero] at l

/-- **Every only-possible metric has the endpoint value in at most two outcomes.** -/
theorem onlyPossible_binary_unique {X : Situation → ℝ} {β s : ℝ}
    (hX : OnlyPossibleMetric β s X) (hβ : β < 0) (hS : S.Ok)
    (hcard : Fintype.card S.Out ≤ 2) : X S = leastPossible β s S := by
  apply le_antisymm
  · rw [leastPossible_eq_mostPossible_of_card_le_two hβ hS hcard]
    exact (hX.between hβ hS).2
  · exact (hX.between hβ hS).1

/-- **Any two only-possible metrics agree in at most two outcomes.** -/
theorem onlyPossible_binary_eq {X Y : Situation → ℝ} {β s : ℝ}
    (hX : OnlyPossibleMetric β s X) (hY : OnlyPossibleMetric β s Y) (hβ : β < 0)
    (hS : S.Ok) (hcard : Fintype.card S.Out ≤ 2) : X S = Y S :=
  (onlyPossible_binary_unique hX hβ hS hcard).trans
    (onlyPossible_binary_unique hY hβ hS hcard).symm

end GoalFree

end SafeAgents
