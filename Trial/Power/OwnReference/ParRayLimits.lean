import Trial.Power.OwnReference.ParContinuity
import Trial.Power.OwnReference.ParNegativeLimits

/-!
# Joint strength limits along fixed-ratio rays

The one-parameter limits in `ParLimits` and `ParNegativeLimits` leave the other
strength fixed.  Along a ray `(β_A, β_P) = (u*t, v*t)`, both varying terms instead
combine into one affine score.  Its slope is the corresponding fixed-ratio
combination of assistance and long-term power, while the shortfall penalty is the
residual score breaking ties.
-/

namespace SafeAgents.Constrained.ParRayLimits

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy

variable {A : Type}

/-- The slope of the varying part of the net score on the ray `(u*t, v*t)`. -/
noncomputable def parRaySlope (P : Par) (c : ChoicePoint A) (r u v : ℝ) (b : A) : ℝ :=
  u * (P.weight r * c.assist b) + v * ((1 - P.weight r) * c.after b)

/-- The part of the net score which remains fixed on every strength ray. -/
noncomputable def parRayResidual (P : Par) (c : ChoicePoint A) (r : ℝ) (b : A) : ℝ :=
  -P.penalty r * max 0 (r - c.after b)

/-- The slope on the diagonal `β_A = β_P = t`, defined as the unit ray so that
all filtered limiting laws agree definitionally with the general ray theorem. -/
noncomputable abbrev parDiagonalSlope (P : Par) (c : ChoicePoint A) (r : ℝ) (b : A) : ℝ :=
  parRaySlope P c r 1 1 b

/-- The diagonal slope is the reference-weighted sum of assistance and power. -/
theorem parDiagonalSlope_eq (P : Par) (c : ChoicePoint A) (r : ℝ) (b : A) :
    parDiagonalSlope P c r b =
      P.weight r * c.assist b + (1 - P.weight r) * c.after b := by
  simp only [parDiagonalSlope, parRaySlope, one_mul]

/-- On a fixed-ratio ray, the constrained law is an affine-score Boltzmann law. -/
theorem law_withStrengths_ray_eq_boltz (P : Par) (hbeta : 0 < P.beta)
    (c : ChoicePoint A) (r u v t : ℝ) :
    (P.withStrengths (u * t) (v * t)).law c r =
      fun a => (boltz c.menu (fun b =>
        t * parRaySlope P c r u v b + parRayResidual P c r b)).toFinsupp a := by
  funext a
  have hbeta' : 0 < (P.withStrengths (u * t) (v * t)).beta := by
    simpa only [Par.withStrengths] using hbeta
  have h := congrFun (law_eq_boltz hbeta' c r) a
  rw [h]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [Par.net_eq]
  simp only [parRaySlope, parRayResidual, Par.withStrengths, Par.weight, Par.penalty]
  ring

/-- On the diagonal, the constrained law is an affine-score Boltzmann law whose
slope mixes assistance and long-term power with the reference-dependent weight. -/
theorem law_withStrengths_diagonal_eq_boltz (P : Par) (hbeta : 0 < P.beta)
    (c : ChoicePoint A) (r t : ℝ) :
    (P.withStrengths t t).law c r =
      fun a => (boltz c.menu (fun b =>
        t * parDiagonalSlope P c r b + parRayResidual P c r b)).toFinsupp a := by
  simpa only [parDiagonalSlope, one_mul] using
    (law_withStrengths_ray_eq_boltz P hbeta c r 1 1 t)

/-- **Positive fixed-ratio ray.**  The law converges to the residual-score
Boltzmann law restricted to the maximisers of the ray slope. -/
theorem tendsto_law_withStrengths_ray_atTop (P : Par) (hP : P.Ok)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r u v : ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hmax : ∀ b ∈ c.menu, parRaySlope P c r u v b ≤ parRaySlope P c r u v a₀)
    (a : A) :
    Tendsto (fun t : ℝ => (P.withStrengths (u * t) (v * t)).law c r a) atTop
      (nhds ((boltz (c.menu.filter fun b =>
        parRaySlope P c r u v b = parRaySlope P c r u v a₀)
        (parRayResidual P c r)).toFinsupp a)) := by
  have h := tendsto_boltz_affine_atTop hc (parRaySlope P c r u v)
    (parRayResidual P c r) ha₀ hmax a
  rw [show (fun t : ℝ => (P.withStrengths (u * t) (v * t)).law c r a) =
      (fun t : ℝ => (boltz c.menu (fun b =>
        t * parRaySlope P c r u v b + parRayResidual P c r b)).toFinsupp a) from by
    funext t
    exact congrFun (law_withStrengths_ray_eq_boltz P hP.beta_pos c r u v t) a]
  exact h

/-- A strict maximiser of the ray slope attracts probability one on a positive ray. -/
theorem tendsto_law_withStrengths_ray_atTop_of_strict (P : Par) (hP : P.Ok)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r u v : ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ →
      parRaySlope P c r u v b < parRaySlope P c r u v a₀) :
    Tendsto (fun t : ℝ => (P.withStrengths (u * t) (v * t)).law c r a₀) atTop
      (nhds 1) := by
  have h := tendsto_boltz_affine_atTop_of_strict hc (parRaySlope P c r u v)
    (parRayResidual P c r) ha₀ hstrict
  rw [show (fun t : ℝ => (P.withStrengths (u * t) (v * t)).law c r a₀) =
      (fun t : ℝ => (boltz c.menu (fun b =>
        t * parRaySlope P c r u v b + parRayResidual P c r b)).toFinsupp a₀) from by
    funext t
    exact congrFun (law_withStrengths_ray_eq_boltz P hP.beta_pos c r u v t) a₀]
  exact h

/-- **Negative fixed-ratio ray.**  The law converges to the residual-score
Boltzmann law restricted to the minimisers of the ray slope. -/
theorem tendsto_law_withStrengths_ray_atBot (P : Par) (hP : P.Ok)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r u v : ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hmin : ∀ b ∈ c.menu, parRaySlope P c r u v a₀ ≤ parRaySlope P c r u v b)
    (a : A) :
    Tendsto (fun t : ℝ => (P.withStrengths (u * t) (v * t)).law c r a) atBot
      (nhds ((boltz (c.menu.filter fun b =>
        parRaySlope P c r u v b = parRaySlope P c r u v a₀)
        (parRayResidual P c r)).toFinsupp a)) := by
  have h := tendsto_boltz_affine_atBot hc (parRaySlope P c r u v)
    (parRayResidual P c r) ha₀ hmin a
  rw [show (fun t : ℝ => (P.withStrengths (u * t) (v * t)).law c r a) =
      (fun t : ℝ => (boltz c.menu (fun b =>
        t * parRaySlope P c r u v b + parRayResidual P c r b)).toFinsupp a) from by
    funext t
    exact congrFun (law_withStrengths_ray_eq_boltz P hP.beta_pos c r u v t) a]
  exact h

/-- A strict minimiser of the ray slope attracts probability one on a negative ray. -/
theorem tendsto_law_withStrengths_ray_atBot_of_strict (P : Par) (hP : P.Ok)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r u v : ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ →
      parRaySlope P c r u v a₀ < parRaySlope P c r u v b) :
    Tendsto (fun t : ℝ => (P.withStrengths (u * t) (v * t)).law c r a₀) atBot
      (nhds 1) := by
  have h := tendsto_boltz_affine_atBot_of_strict hc (parRaySlope P c r u v)
    (parRayResidual P c r) ha₀ hstrict
  rw [show (fun t : ℝ => (P.withStrengths (u * t) (v * t)).law c r a₀) =
      (fun t : ℝ => (boltz c.menu (fun b =>
        t * parRaySlope P c r u v b + parRayResidual P c r b)).toFinsupp a₀) from by
    funext t
    exact congrFun (law_withStrengths_ray_eq_boltz P hP.beta_pos c r u v t) a₀]
  exact h

/-- **Diagonal positive limit.**  Ties between the weighted assistance/power
scores are broken by the fixed shortfall-penalty residual. -/
theorem tendsto_law_withStrengths_diagonal_atTop (P : Par) (hP : P.Ok)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r : ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hmax : ∀ b ∈ c.menu, parDiagonalSlope P c r b ≤ parDiagonalSlope P c r a₀)
    (a : A) :
    Tendsto (fun t : ℝ => (P.withStrengths t t).law c r a) atTop
      (nhds ((boltz (c.menu.filter fun b =>
        parDiagonalSlope P c r b = parDiagonalSlope P c r a₀)
        (parRayResidual P c r)).toFinsupp a)) := by
  have hmax' : ∀ b ∈ c.menu, parRaySlope P c r 1 1 b ≤ parRaySlope P c r 1 1 a₀ := by
    simpa only [parDiagonalSlope, one_mul] using hmax
  simpa only [parDiagonalSlope, one_mul] using
    (tendsto_law_withStrengths_ray_atTop P hP c hc r 1 1 ha₀ hmax' a)

/-- A strict maximiser of the diagonal weighted score attracts probability one. -/
theorem tendsto_law_withStrengths_diagonal_atTop_of_strict (P : Par) (hP : P.Ok)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r : ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ →
      parDiagonalSlope P c r b < parDiagonalSlope P c r a₀) :
    Tendsto (fun t : ℝ => (P.withStrengths t t).law c r a₀) atTop (nhds 1) := by
  have hstrict' : ∀ b ∈ c.menu, b ≠ a₀ →
      parRaySlope P c r 1 1 b < parRaySlope P c r 1 1 a₀ := by
    simpa only [parDiagonalSlope, one_mul] using hstrict
  simpa only [parDiagonalSlope, one_mul] using
    (tendsto_law_withStrengths_ray_atTop_of_strict P hP c hc r 1 1 ha₀ hstrict')

end SafeAgents.Constrained.ParRayLimits
