import Trial.Rules.RoughSoftMissingInfimum
import Trial.Rules.RoughMisplacedInfimum

/-!
# Boundary continuity of the least fixed-horizon soft bounds

The one-sided and coupled recurrences are jointly continuous in softness and in
all of their error inputs.  Combining this with the existing linear/recurrence
sandwiches gives the exact right-hand boundary values of the least bounds.
-/

namespace SafeAgents.Rough.M9Boundary

open Filter Topology Set
open SafeAgents.Rough.TightRecurrence
open SafeAgents.Rough.MissingSoft
open SafeAgents.Rough.MisplacedCoupled
open SafeAgents.Rough.SoftMissingInfimum
open SafeAgents.Rough.MisplacedInfimum
open SafeAgents.Rough.MisplacedHorizon
open SafeAgents.Rough.SoftStructural
open SafeAgents.Rough.SoftPolicy

noncomputable section

variable {α : Type*} {l : Filter α}

/-- Joint continuity of the one-sided missing-waypoint recurrence in softness and
all error inputs. -/
theorem m9_tendsto_wayBounds (m : MetricPar) {b e e₀ : α → ℝ} {b₀ e₁ e₀₁ : ℝ}
    (hb : Tendsto b l (𝓝 b₀)) (he : Tendsto e l (𝓝 e₁))
    (he₀ : Tendsto e₀ l (𝓝 e₀₁)) (n : ℕ) :
    Tendsto (fun x => wayPower {m with β := b x} (e x) (e₀ x) n) l
        (𝓝 (wayPower {m with β := b₀} e₁ e₀₁ n)) ∧
      Tendsto (fun x => wayLevel {m with β := b x} (e x) (e₀ x) n) l
        (𝓝 (wayLevel {m with β := b₀} e₁ e₀₁ n)) := by
  induction n with
  | zero =>
      exact ⟨by simpa only [wayPower_zero] using he₀,
        by simpa only [wayLevel_zero] using he₀⟩
  | succ n ih =>
      have hh : Tendsto
          (fun x => wayHalf {m with β := b x} (e x) (e₀ x) (n + 1)) l
          (𝓝 (wayHalf {m with β := b₀} e₁ e₀₁ (n + 1))) := by
        simpa only [wayHalf] using hb.mul ih.2
      constructor
      · simpa only [wayPower_succ] using (ih.1.add he).add (hh.const_mul 2)
      · have h₁ := (ih.1.add he).add
          ((hh.const_mul 2).mul_const (max 1 (1 / m.η)))
        have h₂ := ih.2.add ((hh.const_mul 2).div_const m.η)
        simpa only [wayLevel_succ] using h₁.max h₂

/-- Joint continuity of the coupled misplaced-chance recurrence in softness and
all error inputs. -/
theorem m9_tendsto_coupledBounds (m : MetricPar)
    {b v lam e₀ : α → ℝ} {b₀ v₁ lam1 e₀₁ : ℝ}
    (hb : Tendsto b l (𝓝 b₀)) (hv : Tendsto v l (𝓝 v₁))
    (hlam : Tendsto lam l (𝓝 lam1)) (he₀ : Tendsto e₀ l (𝓝 e₀₁)) (n : ℕ) :
    Tendsto (fun x => coupledPower {m with β := b x} (v x) (lam x) (e₀ x) n) l
        (𝓝 (coupledPower {m with β := b₀} v₁ lam1 e₀₁ n)) ∧
      Tendsto (fun x => coupledLevel {m with β := b x} (v x) (lam x) (e₀ x) n) l
        (𝓝 (coupledLevel {m with β := b₀} v₁ lam1 e₀₁ n)) := by
  induction n with
  | zero =>
      exact ⟨by simpa only [coupledPower_zero] using he₀,
        by simpa only [coupledLevel_zero] using he₀⟩
  | succ n ih =>
      have hh : Tendsto
          (fun x => coupledHalf {m with β := b x} (v x) (lam x) (e₀ x) (n + 1)) l
          (𝓝 (coupledHalf {m with β := b₀} v₁ lam1 e₀₁ (n + 1))) := by
        simpa only [coupledHalf] using hb.mul (ih.2.add hlam)
      constructor
      · simpa only [coupledPower_succ] using (ih.1.add hv).add (hh.const_mul 2)
      · have h₁ := (hh.const_mul (2 * max 1 (1 / m.η))).add ((ih.1.add hv).add hlam)
        have h₂ := ((hh.const_mul 2).div_const m.η).add (ih.2.add hlam)
        simpa only [coupledLevel_succ] using h₁.max h₂

end

end SafeAgents.Rough.M9Boundary
