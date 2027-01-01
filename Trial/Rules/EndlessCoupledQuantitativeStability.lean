import Trial.Rules.EndlessLevelReadingKernel
import Trial.Rules.EndlessLevelReadingIteration
import Trial.Rules.EndlessIntervalSlopeUniqueness
import Trial.Rules.EndlessWeightedBranchingStability
import Trial.Rules.EndlessCoupledReadingBoundary

/-!
# Quantitative stability of one-room coupled level reading

The scalar fixed-point formulation gives a posteriori residual bounds and an
explicit edge-value perturbation estimate for arbitrary `MoveCoupled` solutions.
The perturbation theorem uses a common interval containing both edge values;
no contraction away from that interval is needed.
-/

namespace SafeAgents.OpenHier.CoupledQuantitativeStability

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.LevelReadingIteration
open SafeAgents.OpenHier.IntervalSlopeUnique
open SafeAgents.OpenHier.CoupledReadingBoundary
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingStability

/-- The home low value of every coupled solution lies in its scalar invariant interval. -/
theorem moveCoupled_lowValues_home_mem_interval
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ} (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    lowValues 1 L home ∈ Icc (min 1 v) (max 1 v) := by
  obtain ⟨_hw, hfix⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc
  exact selfRoomMap_fixedPoint_mem_interval hφ hv (expFactor_pos _ _).le
    (expFactor_one_le_one hd₀) (expFactor_one_le_one hd₁)
    (expFactor_one_le_one hd₂) hfix

/-- A common interval containing `1` and the edge value also contains the coupled home value. -/
theorem moveCoupled_lowValues_home_mem_common_interval
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v a b : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (ha : a ≤ 1) (hb : 1 ≤ b) (hva : v ∈ Icc a b)
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ} (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    lowValues 1 L home ∈ Icc a b := by
  have h := moveCoupled_lowValues_home_mem_interval hφ hv hd₀ hd₁ hd₂ hc
  exact ⟨(le_min ha hva.1).trans h.1, h.2.trans (max_le hb hva.2)⟩

/-- **A posteriori residual bound for an arbitrary coupled solution.**  The candidate
`x` and the coupled home low value are compared in the scalar invariant interval. -/
theorem dist_moveCoupled_lowValues_home_le_residual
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
    dist x (lowValues 1 L home) ≤
      dist x (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x) /
        (1 - K) := by
  obtain ⟨_hw, hfix⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc
  have hws := moveCoupled_lowValues_home_mem_interval hφ hv hd₀ hd₁ hd₂ hc
  exact dist_fixed_le_div hK0 hK1 hcontract hx hws hfix

/-- At a fixed own value, changing only the edge value changes the scalar room map
by at most `e₀ * |v - v'|`. -/
theorem dist_selfRoomMap_edge_le
    {φ : ℝ → ℝ} {e₀ e₁ e₂ v v' w : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (he₀ : 0 ≤ e₀)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) :
    dist (selfRoomMap φ e₀ e₁ e₂ v w) (selfRoomMap φ e₀ e₁ e₂ v' w) ≤
      e₀ * |v - v'| := by
  have he : levelDiscount φ e₁ e₂ w ≤ 1 := levelDiscount_le_one hφ he₁ he₂
  have h := abs_roomValueMap_sub_le (e₀ := e₀) (v := v)
    (e := levelDiscount φ e₁ e₂ w) (v' := v') (e' := levelDiscount φ e₁ e₂ w)
    he₀ he he
  simpa only [selfRoomMap, Real.dist_eq, sub_self, abs_zero, mul_zero, add_zero] using h

/-- Fixed points of two edge-parameterized scalar room maps obey the explicit
conditioning bound `e₀ * |v-v'| / (1-K)` on a common interval. -/
theorem dist_selfRoomMap_fixedPoint_edge_le
    {φ : ℝ → ℝ} {e₀ e₁ e₂ v v' a b K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (he₀ : 0 ≤ e₀)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      dist (selfRoomMap φ e₀ e₁ e₂ v x) (selfRoomMap φ e₀ e₁ e₂ v y) ≤
        K * dist x y)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hfx : IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) x)
    (hfy : IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v') y) :
    dist x y ≤ e₀ * |v - v'| / (1 - K) := by
  exact dist_fixedPoint_le_of_contraction_perturbation
    (F := selfRoomMap φ e₀ e₁ e₂ v) (G := selfRoomMap φ e₀ e₁ e₂ v')
    (S := Icc a b) hK1 hcontract hx hy hfx hfy
    (dist_selfRoomMap_edge_le hφ he₀ he₁ he₂)

/-- **Edge-value stability of arbitrary coupled home low values.**  Only the first
scalar map needs to be contractive; the second coupled solution is arbitrary. -/
theorem dist_moveCoupled_lowValues_home_edge_le
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v v' a b K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v) (hv' : 0 < v')
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (ha : a ≤ 1) (hb : 1 ≤ b) (hva : v ∈ Icc a b) (hv'a : v' ∈ Icc a b)
    (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      dist (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x)
        (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y) ≤
          K * dist x y)
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v' p' V' L') :
    dist (lowValues 1 L home) (lowValues 1 L' home) ≤
      expFactor 1 d₀ * |v - v'| / (1 - K) := by
  obtain ⟨_hw, hfix⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc
  obtain ⟨_hw', hfix'⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc'
  have hx := moveCoupled_lowValues_home_mem_common_interval
    hφ hv hd₀ hd₁ hd₂ ha hb hva hc
  have hy := moveCoupled_lowValues_home_mem_common_interval
    hφ hv' hd₀ hd₁ hd₂ ha hb hv'a hc'
  exact dist_selfRoomMap_fixedPoint_edge_le hφ (expFactor_pos _ _).le
    (expFactor_one_le_one hd₁) (expFactor_one_le_one hd₂) hK1 hcontract hx hy hfix hfix'

/-- **Edge-value stability in the actual level coordinate.**  The additional factor
`1 / (a * log 2)` is the logarithmic level-reading slope above `a > 0`. -/
theorem dist_moveCoupled_level_home_edge_le
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v v' a b K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v) (hv' : 0 < v')
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (ha0 : 0 < a) (ha : a ≤ 1) (hb : 1 ≤ b)
    (hva : v ∈ Icc a b) (hv'a : v' ∈ Icc a b) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      dist (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x)
        (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y) ≤
          K * dist x y)
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v' p' V' L') :
    dist (L home) (L' home) ≤
      (1 / (a * Real.log 2)) *
        (expFactor 1 d₀ * |v - v'| / (1 - K)) := by
  have hx := moveCoupled_lowValues_home_mem_common_interval
    hφ hv hd₀ hd₁ hd₂ ha hb hva hc
  have hy := moveCoupled_lowValues_home_mem_common_interval
    hφ hv' hd₀ hd₁ hd₂ ha hb hv'a hc'
  have hlow := dist_moveCoupled_lowValues_home_edge_le
    hφ hv hv' hd₀ hd₁ hd₂ ha hb hva hv'a hK1 hcontract hc hc'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlevel := abs_levelL_one_sub_le_div ha0 hx.1 hy.1
  have hL : L home = levelL 1 (lowValues 1 L home) := by
    simpa only [lowValues] using (levelL_lowOf one_ne_zero (L home)).symm
  have hL' : L' home = levelL 1 (lowValues 1 L' home) := by
    simpa only [lowValues] using (levelL_lowOf one_ne_zero (L' home)).symm
  rw [Real.dist_eq, hL, hL']
  calc
    |levelL 1 (lowValues 1 L home) - levelL 1 (lowValues 1 L' home)| ≤
        (1 / (a * Real.log 2)) *
          |lowValues 1 L home - lowValues 1 L' home| := hlevel
    _ ≤ (1 / (a * Real.log 2)) *
          (expFactor 1 d₀ * |v - v'| / (1 - K)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.dist_eq] using hlow

/-- **The edge-value bound is attained by coupled solutions.**  At zero durations the
canonical home low value is exactly the edge value.  Thus the distance is `|v-v'|`,
exactly the general bound with `K = 0` and unit leaving discount. -/
theorem moveCoupled_zeroDurations_edge_bound_sharp {v v' : ℝ}
    (hv : 0 < v) (hv' : 0 < v') :
    ∃ p V L p' V' L',
      MoveCoupled constantHalf 0 0 0 v p V L ∧
      MoveCoupled constantHalf 0 0 0 v' p' V' L' ∧
      dist (lowValues 1 L home) (lowValues 1 L' home) =
        expFactor 1 0 * |v - v'| / (1 - (0 : ℝ)) := by
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  have hlow : lowValues 1 (canonicalLevel v v) home = v := by
    rw [lowValues_canonicalLevel hv hv]
    rfl
  have hlow' : lowValues 1 (canonicalLevel v' v') home = v' := by
    rw [lowValues_canonicalLevel hv' hv']
    rfl
  refine ⟨uniformPolicy, unitCounts, canonicalLevel v v,
    uniformPolicy, unitCounts, canonicalLevel v' v',
    moveCoupled_zeroDurations_canonical hφ hv,
    moveCoupled_zeroDurations_canonical hφ hv', ?_⟩
  rw [hlow, hlow', SafeAgents.expFactor_zero]
  simp [Real.dist_eq]

end SafeAgents.OpenHier.CoupledQuantitativeStability
