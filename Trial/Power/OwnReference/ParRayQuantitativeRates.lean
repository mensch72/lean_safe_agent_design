import Trial.Power.OwnReference.ParRayLimits
import Trial.Power.OwnReference.ParOwnBranch

/-!
# Quantitative convergence rates along constrained-family strength rays

The qualitative ray limits are refined here by finite-time exponential bounds.
For a general finite menu, every action's probability is bounded by its
exponential odds against any fixed menu action.  On a two-action menu this
gives an exact sigmoid formula and an explicit exponential bound for the
probability defect of the preferred action.
-/

namespace SafeAgents.Constrained.ParRayQuantitativeRates

open Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParRayLimits
open SafeAgents.Constrained.ParOwnBranch

variable {A : Type}

/-- An affine-score Boltzmann probability is at most its exponential odds
against any fixed action of the menu. -/
theorem boltz_affine_le_exp_sub {l : List A} (hn : l.Nodup) (α d : A → ℝ)
    {a a₀ : A} (ha : a ∈ l) (ha₀ : a₀ ∈ l) (t : ℝ) :
    (boltz l (fun b => t * α b + d b)).toFinsupp a ≤
      Real.exp (t * (α a - α a₀) + (d a - d a₀)) := by
  rw [boltz_apply hn _ ha]
  have hden : Real.exp (t * α a₀ + d a₀) ≤
      (l.map fun b => Real.exp (t * α b + d b)).sum := by
    refine List.single_le_sum ?_ _ (List.mem_map.2 ⟨a₀, ha₀, rfl⟩)
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact (Real.exp_pos _).le
  have hdiv := div_le_div_of_nonneg_left (Real.exp_pos (t * α a + d a)).le
    (Real.exp_pos (t * α a₀ + d a₀)) hden
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  ring

/-- On a fixed-ratio Par ray, every action's probability is bounded by its
exponential odds against any fixed available action.  In particular, a
strict slope gap gives exponential convergence to zero. -/
theorem law_withStrengths_ray_le_exp_sub (P : Par) (hbeta : 0 < P.beta)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r u v t : ℝ)
    {a a₀ : A} (ha : a ∈ c.menu) (ha₀ : a₀ ∈ c.menu) :
    (P.withStrengths (u * t) (v * t)).law c r a ≤
      Real.exp (t * (parRaySlope P c r u v a - parRaySlope P c r u v a₀) +
        (parRayResidual P c r a - parRayResidual P c r a₀)) := by
  rw [congrFun (law_withStrengths_ray_eq_boltz P hbeta c r u v t) a]
  exact boltz_affine_le_exp_sub hc _ _ ha ha₀ t

/-- On a two-action menu, the Par ray law is the sigmoid of the affine
slope-and-residual gap. -/
theorem law_withStrengths_ray_two_eq_sigmoid (P : Par) (hbeta : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v t : ℝ) :
    (P.withStrengths (u * t) (v * t)).law c r a =
      Real.sigmoid (t * (parRaySlope P c r u v a - parRaySlope P c r u v b) +
        (parRayResidual P c r a - parRayResidual P c r b)) := by
  have hbeta' : 0 < (P.withStrengths (u * t) (v * t)).beta := by
    simpa only [Par.withStrengths] using hbeta
  have hnet : (P.withStrengths (u * t) (v * t)).net c r a -
      (P.withStrengths (u * t) (v * t)).net c r b =
      t * (parRaySlope P c r u v a - parRaySlope P c r u v b) +
        (parRayResidual P c r a - parRayResidual P c r b) := by
    rw [Par.net_eq, Par.net_eq]
    simp only [parRaySlope, parRayResidual, Par.withStrengths, Par.weight, Par.penalty]
    ring
  rw [law_two hbeta' hab hm, hnet]

/-- The probability defect of the first action on a two-action Par ray is
bounded by the exponential of the negated affine gap. -/
theorem one_sub_law_withStrengths_ray_two_le_exp (P : Par) (hbeta : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b])
    (r u v t : ℝ) :
    1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
      Real.exp (-(t * (parRaySlope P c r u v a - parRaySlope P c r u v b) +
        (parRayResidual P c r a - parRayResidual P c r b))) := by
  have hlog (x : ℝ) : 1 - Real.sigmoid x ≤ Real.exp (-x) := by
    calc
      1 - Real.sigmoid x = Real.sigmoid x * Real.exp (-x) := by
        rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
      _ ≤ 1 * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (Real.sigmoid_le_one x) (Real.exp_pos _).le
      _ = Real.exp (-x) := one_mul _
  rw [law_withStrengths_ray_two_eq_sigmoid P hbeta hab hm]
  exact hlog _

/-- Explicit constant-times-exponential form of the two-action ray rate.
The constant `exp ρ` only needs to dominate the negated residual gap. -/
theorem one_sub_law_withStrengths_ray_two_le_exp_mul_exp_neg
    (P : Par) (hbeta : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r u v : ℝ) {ρ : ℝ}
    (hρ : -(parRayResidual P c r a - parRayResidual P c r b) ≤ ρ) (t : ℝ) :
    1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
      Real.exp ρ * Real.exp (-(t *
        (parRaySlope P c r u v a - parRaySlope P c r u v b))) := by
  calc
    1 - (P.withStrengths (u * t) (v * t)).law c r a ≤
        Real.exp (-(t * (parRaySlope P c r u v a - parRaySlope P c r u v b) +
          (parRayResidual P c r a - parRayResidual P c r b))) :=
      one_sub_law_withStrengths_ray_two_le_exp P hbeta hab hm r u v t
    _ = Real.exp (-(parRayResidual P c r a - parRayResidual P c r b)) *
        Real.exp (-(t * (parRaySlope P c r u v a - parRaySlope P c r u v b))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ρ * Real.exp (-(t *
        (parRaySlope P c r u v a - parRaySlope P c r u v b))) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hρ) (Real.exp_pos _).le

/-- On the explicit high-point diagonal at reference `1`, the defect from
probability one is at most `exp (-t)`. -/
theorem one_sub_high_law_diagonal_le_exp_neg (t : ℝ) :
    1 - (strengthPar.withStrengths t t).law highPoint 1 true ≤ Real.exp (-t) := by
  have hlog (x : ℝ) : 1 - Real.sigmoid x ≤ Real.exp (-x) := by
    calc
      1 - Real.sigmoid x = Real.sigmoid x * Real.exp (-x) := by
        rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
      _ ≤ 1 * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (Real.sigmoid_le_one x) (Real.exp_pos _).le
      _ = Real.exp (-x) := one_mul _
  rw [high_law_true t t 1 (by norm_num)]
  exact hlog t

end SafeAgents.Constrained.ParRayQuantitativeRates
