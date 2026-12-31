import Trial.Power.UncertainLearning
import SafeAgents.Power.CompoundMetric

/-!
# Uncertainty among whole hierarchies

A finite family of hierarchies shares its shape and has a finite type of
observations, interpreted in each hierarchy by a model-dependent map. If each
hierarchy's own metric powers obey `Uncertain.TimeRule` there with the same
discount, `Uncertain.beliefs_timeRule` applies to the individual and long-term
powers of those hierarchies. The per-hierarchy rule is an explicit hypothesis:
in general a random wait and its landing are correlated, so the hierarchy
`lowCount` equation does not by itself give a situation-only discount.
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

variable {M H A Ar ι : Type} {St : ι → Type}

/-- The individual powers of a family of hierarchies, indexed by the uncertain model. -/
noncomputable def hierarchyI (Hy : M → Hierarchy ℝ ℝ H A Ar ι St) (par : MetricPar)
    (Vbar : M → H → Sit ι St → ℝ) : M → Sit ι St → H → ℝ :=
  fun m s h => (Hy m).metricI par (Vbar m) h s

/-- The aggregate present powers of a family of hierarchies. -/
noncomputable def hierarchyP [Fintype H] (Hy : M → Hierarchy ℝ ℝ H A Ar ι St) (par : MetricPar)
    (Vbar : M → H → Sit ι St → ℝ) : M → Sit ι St → ℝ :=
  fun m s => (Hy m).metricP par (Vbar m) s

/-- The long-term powers of a family of hierarchies. -/
noncomputable def hierarchyL [Fintype H] (Hy : M → Hierarchy ℝ ℝ H A Ar ι St) (par : MetricPar)
    (Vbar : M → H → Sit ι St → ℝ) (VLbar : M → Sit ι St → ℝ) : M → Sit ι St → ℝ :=
  fun m s => (Hy m).metricL par (Vbar m) (VLbar m) s

/-- **The belief rule for uncertainty among whole hierarchies.** All hierarchies
have the same shape, players, metric parameters and discount. A finite type `S`
of observations is interpreted in each hierarchy by `σ m`; the underlying list
of hierarchy situations need not be finite. Their numbers of humans are
identified by `hHumans`, and each one's own metric powers are assumed to obey
`TimeRule` on `S`. The mean over the uncertain hierarchies then obeys the belief
rule, with the posterior after each next observation. -/
theorem beliefs_hierarchy_timeRule [Fintype M] [Fintype H]
    {S : Type} [Fintype S] (σ : M → S → Sit ι St)
    (Hy : M → Hierarchy ℝ ℝ H A Ar ι St) (par : MetricPar) (hη : par.η ≠ 0)
    (κ : ℝ) (a : S → ℝ) {T : M → S → S → ℝ}
    (hT : ∀ m s, IsLaw (T m s)) (ω : H → ℝ) (hHumans : ∀ m, (Hy m).humans = ω)
    (Vbar : M → H → Sit ι St → ℝ) (VLbar : M → Sit ι St → ℝ)
    (h : ∀ m, TimeRule par.η κ a (T m)
      (fun s => hierarchyP Hy par Vbar m (σ m s))
      (fun s => hierarchyL Hy par Vbar VLbar m (σ m s)))
    {p : M → ℝ} (hp : IsLaw p) (s : S) :
    lowOf par.η (levelP par.η p fun m => hierarchyL Hy par Vbar VLbar m (σ m s)) =
      κ * (1 - a s) * lowOf par.η
          (modelsLast par.η par.ξ ω M p fun m => hierarchyI Hy par Vbar m (σ m s)) +
        a s * ∑ s', seenChance p (fun m => T m s) s' *
          lowOf par.η (levelP par.η (beliefAfter p (fun m => T m s) s')
            fun m => hierarchyL Hy par Vbar VLbar m (σ m s')) := by
  apply beliefs_timeRule hη κ par.ξ a hT ω
    (fun m s h => hierarchyI Hy par Vbar m (σ m s) h)
    (fun m s => hierarchyL Hy par Vbar VLbar m (σ m s)) ?_ hp s
  intro m
  unfold hierarchyI
  simpa only [TimeRule, hierarchyP, Hierarchy.metricP, hHumans m] using h m

end Uncertain

end SafeAgents
