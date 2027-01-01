import Trial.Rules.EndlessCoupledQuantitativeStability

/-!
# Residual bounds in the actual level coordinate

The scalar coupled-room estimates are naturally stated for low values `w = 2^(-L)`.
On a positive invariant interval, the logarithmic reading `L = levelL 1 w` has an
explicit Lipschitz constant.  This file transfers both the a posteriori residual bound
and the geometric iterate bound to the actual home level, without adding any
contraction or continuity hypothesis beyond the scalar ones.
-/

namespace SafeAgents.OpenHier.OpenLevelResidual

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.LevelReadingIteration
open SafeAgents.OpenHier.IntervalSlopeUnique
open SafeAgents.OpenHier.CoupledQuantitativeStability

/-- A low-value distance bound becomes a level-distance bound above a positive lower
endpoint.  The factor is the explicit slope of `levelL 1`. -/
theorem dist_levelL_one_le_of_dist_le {a x y R : ℝ} (ha : 0 < a)
    (hx : a ≤ x) (hy : a ≤ y) (h : dist x y ≤ R) :
    dist (levelL 1 x) (levelL 1 y) ≤ (1 / (a * Real.log 2)) * R := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.dist_eq] at h ⊢
  calc
    |levelL 1 x - levelL 1 y| ≤ (1 / (a * Real.log 2)) * |x - y| :=
      abs_levelL_one_sub_le_div ha hx hy
    _ ≤ (1 / (a * Real.log 2)) * R :=
      mul_le_mul_of_nonneg_left h (by positivity)

/-- **A posteriori residual bound for the actual coupled home level.**  The candidate
`x` is a low value in the invariant interval; its residual is measured by the scalar
room map, and the conclusion concerns `levelL 1 x` versus `L home`. -/
theorem dist_moveCoupled_level_home_le_residual
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc (min 1 v) (max 1 v),
      ∀ y ∈ Icc (min 1 v) (max 1 v),
        dist (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x)
          (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y) ≤
            K * dist x y)
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ} (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    {x : ℝ} (hx : x ∈ Icc (min 1 v) (max 1 v)) :
    dist (levelL 1 x) (L home) ≤
      (1 / (min 1 v * Real.log 2)) *
        (dist x (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x) /
          (1 - K)) := by
  have hlow := dist_moveCoupled_lowValues_home_le_residual
    hφ hv hd₀ hd₁ hd₂ hK0 hK1 hcontract hc hx
  have hws := moveCoupled_lowValues_home_mem_interval hφ hv hd₀ hd₁ hd₂ hc
  have ha : 0 < min (1 : ℝ) v := lt_min zero_lt_one hv
  have hL : L home = levelL 1 (lowValues 1 L home) := by
    simpa only [lowValues] using (levelL_lowOf one_ne_zero (L home)).symm
  rw [hL]
  exact dist_levelL_one_le_of_dist_le ha hx.1 hws.1 hlow

/-- **Geometric iterate error in the actual coupled home level.**  The `n`-th scalar
iterate is read through `levelL 1`; its error has the usual `K^n` factor and the same
logarithmic slope factor as the residual bound. -/
theorem dist_moveCoupled_level_home_iterate_le_residual
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc (min 1 v) (max 1 v),
      ∀ y ∈ Icc (min 1 v) (max 1 v),
        dist (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x)
          (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y) ≤
            K * dist x y)
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ} (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    {x : ℝ} (hx : x ∈ Icc (min 1 v) (max 1 v)) (n : ℕ) :
    dist (levelL 1 ((selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v)^[n] x))
      (L home) ≤
      (1 / (min 1 v * Real.log 2)) *
        (K ^ n * dist x (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x) /
          (1 - K)) := by
  obtain ⟨_hw, hfix⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc
  have hws := moveCoupled_lowValues_home_mem_interval hφ hv hd₀ hd₁ hd₂ hc
  have hmaps : MapsTo
      (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v)
      (Icc (min 1 v) (max 1 v)) (Icc (min 1 v) (max 1 v)) :=
    mapsTo_selfRoomMap_Icc hφ hv
      (expFactor_pos 1 d₀) (expFactor_one_le_one hd₀)
      (expFactor_pos 1 d₁) (expFactor_one_le_one hd₁)
      (expFactor_pos 1 d₂) (expFactor_one_le_one hd₂)
  have hiter : (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v)^[n] x ∈
      Icc (min 1 v) (max 1 v) := iterate_mem_of_mapsTo hmaps hx n
  have hlow := dist_iterate_fixed_le_div hK0 hK1 hmaps hcontract hx hws hfix n
  have ha : 0 < min (1 : ℝ) v := lt_min zero_lt_one hv
  have hL : L home = levelL 1 (lowValues 1 L home) := by
    simpa only [lowValues] using (levelL_lowOf one_ne_zero (L home)).symm
  rw [hL]
  exact dist_levelL_one_le_of_dist_le ha hiter.1 hws.1 hlow

end SafeAgents.OpenHier.OpenLevelResidual
