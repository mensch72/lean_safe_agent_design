import Trial.Rules.HierRealRule
import Trial.Rules.HierOneBest

/-!
# Convex sublevel sets of the overseer account with a single order

When the overseer has only one order, `orderStep` is linear in the robot's lottery,
so the overseer account `lotCost d (.inr .steer) s` has convex sublevel sets on the
menu even for an arbitrary list of cells (`lotCost_steer_convex_of_singleton_orders`),
and the cell-wise criterion `lotCost_steer_le_iff` is explicit. This complements the
counterexample `HierOverseerConvexity` with several orders.
-/


namespace SafeAgents

open Hierarchy Constrained Finset Responsibility
open HierProposal (meanAct)
open OpenHier (keepTo)

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

/-- A sublevel set of `max 0 (k - f)` is convex when `f` is affine on mixtures. -/
theorem convex_lawsOn_max_zero_sub_of_affine {Ar : Type} (t : Finset Ar) (k C : ℝ)
    (f : (Ar → ℝ) → ℝ) (hC : 0 ≤ C)
    (hf : ∀ p q : Ar → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • p + b • q) = a * f p + b * f q) :
    Convex ℝ {p | p ∈ lawsOn t.toList ∧ max 0 (k - f p) ≤ C} := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_lawsOn _ hp.1 hq.1 ha hb hab, ?_⟩
  rw [max_le_iff]
  refine ⟨hC, ?_⟩
  have hp' := (max_le_iff.1 hp.2).2
  have hq' := (max_le_iff.1 hq.2).2
  rw [hf p q a b ha hb hab]
  have h := add_le_add (mul_le_mul_of_nonneg_left hp' ha)
    (mul_le_mul_of_nonneg_left hq' hb)
  have hid : k - (a * f p + b * f q) = a * (k - f p) + b * (k - f q) := by
    linear_combination -k * hab
  rw [hid]
  calc
    a * (k - f p) + b * (k - f q) ≤ a * C + b * C := h
    _ = C := by rw [← add_mul, hab, one_mul]

/-- With one order, `orderStep` is the mean over the robot's actions. -/
theorem orderStep_singleton (D : HierProposal H A Ar B Γ Θ ι St) (s : Sit ι St)
    (v : Sit ι St → ℝ) (x : B) (h : D.ordersAt s = [x]) (p : Ar → ℝ) :
    D.orderStep p s v = meanAct (D.hier.base.menuAt s) p fun a =>
      OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => v) s := by
  unfold orderStep
  rw [h]
  rfl

/-- With one order, `orderStep` preserves mixtures. -/
theorem orderStep_singleton_mixture (D : HierProposal H A Ar B Γ Θ ι St) (s : Sit ι St)
    (v : Sit ι St → ℝ) (x : B) (h : D.ordersAt s = [x]) (p q : Ar → ℝ)
    (a b : ℝ) :
    D.orderStep (a • p + b • q) s v = a * D.orderStep p s v + b * D.orderStep q s v := by
  rw [orderStep_singleton D s v x h, orderStep_singleton D s v x h,
    orderStep_singleton D s v x h]
  unfold meanAct
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- For one cell and one order, the overseer account has convex sublevel sets. -/
theorem lotCost_steer_convex_of_singleton [Fintype H]
    (D : HierProposal H A Ar B Γ Θ ι St) (d : Sit ι St → Ar) (s : Sit ι St)
    (c : Sit ι St → Bool) (x : B) (hc : D.cells = [c]) (ho : D.ordersAt s = [x])
    {C : ℝ} (hC : 0 ≤ C) :
    Convex ℝ {p | p ∈ lawsOn (D.hier.base.menuAt s).toList ∧
      D.lotCost d (.inr .steer) s p ≤ C} := by
  let k : ℝ := D.canPrevent c (keepTo d) s
  let f : (Ar → ℝ) → ℝ := fun p => D.orderStep p s (D.canPrevent c (keepTo d))
  have hcost : ∀ p : Ar → ℝ, D.lotCost d (.inr .steer) s p = max 0 (k - f p) := by
    intro p
    simp [lotCost, orderLoss, hc, k, f, Responsibility.lmax]
  have hset : {p | p ∈ lawsOn (D.hier.base.menuAt s).toList ∧
      D.lotCost d (.inr .steer) s p ≤ C} =
      {p | p ∈ lawsOn (D.hier.base.menuAt s).toList ∧ max 0 (k - f p) ≤ C} := by
    ext p
    simp only [Set.mem_setOf_eq]
    rw [hcost]
  rw [hset]
  exact convex_lawsOn_max_zero_sub_of_affine _ k C f hC fun p q a b _ _ _ =>
    orderStep_singleton_mixture D s _ x ho p q a b

/-- For nonnegative `C`, an order loss is at most `C` exactly when its unclipped loss is. -/
theorem orderLoss_le_iff (D : HierProposal H A Ar B Γ Θ ι St) (d : Sit ι St → Ar)
    (c : Sit ι St → Bool) (s : Sit ι St) (p : Ar → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    D.orderLoss d c s p ≤ C ↔
      D.canPrevent c (keepTo d) s - D.orderStep p s (D.canPrevent c (keepTo d)) ≤ C := by
  unfold orderLoss
  rw [max_le_iff, and_iff_right hC]

/-- The steer account bound is equivalent to all cell-wise order-loss bounds. -/
theorem lotCost_steer_le_iff [Fintype H] (D : HierProposal H A Ar B Γ Θ ι St)
    (d : Sit ι St → Ar) (s : Sit ι St) (p : Ar → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    D.lotCost d (.inr .steer) s p ≤ C ↔
      ∀ c ∈ D.cells, D.orderLoss d c s p ≤ C := by
  unfold lotCost
  rw [max_le_iff, and_iff_right hC]
  cases hcells : D.cells with
  | nil => simp [Responsibility.lmax, hC]
  | cons c cs =>
      constructor
      · intro h c' hc'
        exact (le_lmax _ hc').trans h
      · intro h
        exact lmax_le _ (List.cons_ne_nil _ _) h

/-- With one order, all overseer sublevel sets are convex, for any list of cells. -/
theorem lotCost_steer_convex_of_singleton_orders [Fintype H]
    (D : HierProposal H A Ar B Γ Θ ι St) (d : Sit ι St → Ar) (s : Sit ι St)
    (x : B) (ho : D.ordersAt s = [x]) {C : ℝ} (hC : 0 ≤ C) :
    Convex ℝ {p | p ∈ lawsOn (D.hier.base.menuAt s).toList ∧
      D.lotCost d (.inr .steer) s p ≤ C} := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_lawsOn _ hp.1 hq.1 ha hb hab, ?_⟩
  have hp' : ∀ c ∈ D.cells, D.orderLoss d c s p ≤ C :=
    (lotCost_steer_le_iff D d s p hC).1 hp.2
  have hq' : ∀ c ∈ D.cells, D.orderLoss d c s q ≤ C :=
    (lotCost_steer_le_iff D d s q hC).1 hq.2
  rw [lotCost_steer_le_iff D d s (a • p + b • q) hC]
  intro c hc
  have hpc := (orderLoss_le_iff D d c s p hC).1 (hp' c hc)
  have hqc := (orderLoss_le_iff D d c s q hC).1 (hq' c hc)
  rw [orderLoss_le_iff D d c s (a • p + b • q) hC]
  rw [orderStep_singleton_mixture D s _ x ho p q a b]
  let k : ℝ := D.canPrevent c (keepTo d) s
  let u : ℝ := D.orderStep p s (D.canPrevent c (keepTo d))
  let v : ℝ := D.orderStep q s (D.canPrevent c (keepTo d))
  have h := add_le_add (mul_le_mul_of_nonneg_left hpc ha)
    (mul_le_mul_of_nonneg_left hqc hb)
  have hid : k - (a * u + b * v) = a * (k - u) + b * (k - v) := by
    linear_combination -k * hab
  change k - (a * u + b * v) ≤ C
  rw [hid]
  calc
    a * (k - u) + b * (k - v) ≤ a * C + b * C := h
    _ = C := by rw [← add_mul, hab, one_mul]

end HierProposal

end SafeAgents
