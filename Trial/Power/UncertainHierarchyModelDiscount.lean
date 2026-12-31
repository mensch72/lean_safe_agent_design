import Trial.Power.UncertainHierarchies
import Trial.Power.UncertainModelDiscount

/-!
# Uncertainty among hierarchies with model-dependent waits

The common-discount hypothesis of `beliefs_hierarchy_timeRule` is too strong when
 different hierarchies have different random waits.  This file lifts the
model-dependent belief rule to whole hierarchies.  The present contribution uses
the survival belief and each transition uses the discount-weighted posterior.
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

variable {M H A Ar ι : Type} {St : ι → Type}

/-- **The belief rule for whole hierarchies with model-dependent discounts.**
Each hierarchy has its own situation-dependent discount `a m`.  No nonzero
normalization hypothesis is needed: zero-mass contributions vanish by the same
convention as `beliefAfter`.  The per-hierarchy `TimeRule` hypotheses are kept
explicit; this theorem isolates the aggregation step from the count recursion.
-/
theorem beliefs_hierarchy_timeRule_modelDiscount [Fintype M] [Fintype H]
    {S : Type} [Fintype S] (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ ℝ H A Ar ι St) (par : MetricPar) (hη : par.η ≠ 0)
    (κ : ℝ) (a : M → S → ℝ) (ha₀ : ∀ m s, 0 ≤ a m s) (ha₁ : ∀ m s, a m s ≤ 1)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s))
    (ω : H → ℝ) (hHumans : ∀ m, (Hy m).humans = ω)
    (Vbar : M → H → Sit ι St → ℝ) (VLbar : M → Sit ι St → ℝ)
    (h : ∀ m, TimeRule par.η κ (a m) (T m)
      (fun s => hierarchyP Hy par Vbar m (σ m s))
      (fun s => hierarchyL Hy par Vbar VLbar m (σ m s)))
    {p : M → ℝ} (hp : IsLaw p) (s : S) :
    lowOf par.η (levelP par.η p fun m => hierarchyL Hy par Vbar VLbar m (σ m s)) =
      κ * survivalMass p a s *
          lowOf par.η (levelP par.η (survivalBelief p a s) fun m =>
            levelP par.ξ ω (hierarchyI Hy par Vbar m (σ m s))) +
        ∑ s', waitChance p a T s s' *
          lowOf par.η (levelP par.η (waitBelief p a T s s')
            fun m => hierarchyL Hy par Vbar VLbar m (σ m s')) := by
  apply beliefs_timeRule_modelDiscount hη κ par.ξ a ha₀ ha₁ hT ω
    (fun m s h => hierarchyI Hy par Vbar m (σ m s) h)
    (fun m s => hierarchyL Hy par Vbar VLbar m (σ m s)) ?_ hp s
  intro m
  unfold hierarchyI
  simpa only [TimeRule, hierarchyP, Hierarchy.metricP, hHumans m] using h m

end Uncertain

end SafeAgents
