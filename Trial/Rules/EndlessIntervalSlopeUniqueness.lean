import Trial.Rules.EndlessLevelReadingKernel
import Trial.Rules.EndlessLevelReadingBoundary
import Trial.Rules.EndlessLevelReadingDiscontinuous
import Trial.Rules.EndlessWeightedBranching

/-!
# Interval-only contraction and explicit level-slope uniqueness

Every fixed point of the one-room level-reading map automatically lies between `1`
and the edge value.  Consequently contraction is needed only on that closed
interval, not on the whole positive half-line.  We also convert a global slope
bound on the level law `φ` into a Lipschitz bound after the logarithmic level
reading, and transfer the resulting explicit scalar uniqueness criterion to the
coupled policy/level system.
-/

namespace SafeAgents.OpenHier.IntervalSlopeUnique

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.LevelReadingBoundary
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.EndlessRoomDifferent

/-! ### Logarithmic level reading on an interval bounded away from zero -/

/-- On `x ≤ y`, the logarithm increment is at most the increment divided by a
common positive lower bound. -/
theorem log_sub_le_div_of_le {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y)
    (hxy : x ≤ y) : Real.log y - Real.log x ≤ (y - x) / a := by
  have hx0 : 0 < x := ha.trans_le hx
  have hy0 : 0 < y := ha.trans_le hy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hid : y / x - 1 = (y - x) / x := by
    field_simp [hx0.ne']
    <;> ring
  rw [hid] at hlog
  have hdiv : (y - x) / x ≤ (y - x) / a :=
    div_le_div_of_nonneg_left (sub_nonneg.2 hxy) ha hx
  linarith

/-- The natural logarithm is `1 / a`-Lipschitz above a positive lower bound `a`. -/
theorem abs_log_sub_le_div {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  rcases le_total x y with hxy | hyx
  · have hlog : Real.log x ≤ Real.log y := Real.log_le_log (ha.trans_le hx) hxy
    rw [abs_of_nonpos (sub_nonpos.2 hlog), abs_of_nonpos (sub_nonpos.2 hxy)]
    have h := log_sub_le_div_of_le ha hx hy hxy
    convert h using 1 <;> ring
  · have hlog : Real.log y ≤ Real.log x := Real.log_le_log (ha.trans_le hy) hyx
    rw [abs_of_nonneg (sub_nonneg.2 hlog), abs_of_nonneg (sub_nonneg.2 hyx)]
    exact log_sub_le_div_of_le ha hy hx hyx

/-- The unit-exponent level map `levelL 1` has explicit slope at most
`1 / (a * log 2)` above `a > 0`. -/
theorem abs_levelL_one_sub_le_div {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |levelL 1 x - levelL 1 y| ≤ (1 / (a * Real.log 2)) * |x - y| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := abs_log_sub_le_div ha hx hy
  have hid : levelL 1 x - levelL 1 y =
      -(Real.log x - Real.log y) / Real.log 2 := by
    simp only [levelL, one_div, inv_one, neg_one_mul, Real.logb]
    ring
  rw [hid, abs_div, abs_neg, abs_of_pos hlog2]
  calc
    |Real.log x - Real.log y| / Real.log 2 ≤ (|x - y| / a) / Real.log 2 :=
      (div_le_div_iff_of_pos_right hlog2).2 hlog
    _ = (1 / (a * Real.log 2)) * |x - y| := by
      field_simp [ha.ne', hlog2.ne']
      <;> ring

/-- A global `M`-slope bound on `φ` gives an explicit Lipschitz bound for the
composed level reading on the invariant interval between `1` and `v`. -/
theorem levelReadingLipschitzOn_of_lipschitz {φ : ℝ → ℝ} {v M : ℝ}
    (hv : 0 < v) (hM : 0 ≤ M)
    (hφslope : ∀ x y, |φ x - φ y| ≤ M * |x - y|) :
    LevelReadingLipschitzOn φ v (M / (min 1 v * Real.log 2)) := by
  intro x hx y hy
  have ha : 0 < min (1 : ℝ) v := lt_min zero_lt_one hv
  have hlevel := abs_levelL_one_sub_le_div ha hx.1 hy.1
  calc
    |φ (levelL 1 x) - φ (levelL 1 y)| ≤ M * |levelL 1 x - levelL 1 y| :=
      hφslope _ _
    _ ≤ M * ((1 / (min 1 v * Real.log 2)) * |x - y|) :=
      mul_le_mul_of_nonneg_left hlevel hM
    _ = (M / (min 1 v * Real.log 2)) * |x - y| := by ring

/-! ### Fixed points automatically lie in the invariant interval -/

/-- Any fixed point, without a separate positivity hypothesis, lies between `1`
and the positive edge value. -/
theorem selfRoomMap_fixedPoint_mem_interval {φ : ℝ → ℝ} {e₀ e₁ e₂ v w : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (he₀0 : 0 ≤ e₀) (he₀1 : e₀ ≤ 1) (he₁1 : e₁ ≤ 1) (he₂1 : e₂ ≤ 1)
    (hfixed : IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) w) :
    w ∈ Icc (min 1 v) (max 1 v) := by
  rw [← hfixed.eq]
  exact roomValueMap_mem_Icc_of_nonneg hv he₀0 he₀1
    (levelDiscount_le_one hφ he₁1 he₂1)

/-- Contraction only on the invariant interval gives uniqueness of all fixed
points; no contraction on the rest of the positive half-line is needed. -/
theorem selfRoomMap_fixedPoint_unique_of_contractionOn_interval
    {φ : ℝ → ℝ} {e₀ e₁ e₂ v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (he₀0 : 0 ≤ e₀) (he₀1 : e₀ ≤ 1) (he₁1 : e₁ ≤ 1) (he₂1 : e₂ ≤ 1)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc (min 1 v) (max 1 v), ∀ y ∈ Icc (min 1 v) (max 1 v),
      dist (selfRoomMap φ e₀ e₁ e₂ v x) (selfRoomMap φ e₀ e₁ e₂ v y) ≤
        K * dist x y)
    {x y : ℝ} (hfx : IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) x)
    (hfy : IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) y) : x = y := by
  exact fixedPoint_unique_of_contractionOn hK0 hK1 hcontract
    (selfRoomMap_fixedPoint_mem_interval hφ hv he₀0 he₀1 he₁1 he₂1 hfx)
    (selfRoomMap_fixedPoint_mem_interval hφ hv he₀0 he₀1 he₁1 he₂1 hfy) hfx hfy

/-! ### Explicit room-map slope bounds -/

/-- A Lipschitz bound after level reading gives a completely explicit Lipschitz
constant for the self-referential room map on the invariant interval. -/
theorem dist_selfRoomMap_le_of_levelReadingLipschitzOn
    {φ : ℝ → ℝ} {e₀ e₁ e₂ v L : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (he₀ : 0 ≤ e₀)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1)
    (hLall : LevelReadingLipschitzOn φ v L)
    {x y : ℝ} (hx : x ∈ Icc (min 1 v) (max 1 v))
    (hy : y ∈ Icc (min 1 v) (max 1 v)) :
    dist (selfRoomMap φ e₀ e₁ e₂ v x) (selfRoomMap φ e₀ e₁ e₂ v y) ≤
      (e₀ * (|v - 1| * |e₁ - e₂| * L)) * dist x y := by
  have hout : v ∈ Icc (min (1 : ℝ) v) (max 1 v) :=
    ⟨min_le_right _ _, le_max_right _ _⟩
  have h := abs_selfRoomMap_sub_le (v := v) (outside := v) (outside' := v)
    (own := x) (own' := y) (L := L) hφ he₀ he₁ he₂ hout (hLall x hx y hy)
  rw [Real.dist_eq, Real.dist_eq]
  simp only [sub_self, abs_zero, mul_zero, add_zero] at h
  convert h using 1 <;> ring

/-- A global slope bound on `φ` yields the room-map constant
`e₀ * |v - 1| * |e₁ - e₂| * M / (min 1 v * log 2)`. -/
theorem dist_selfRoomMap_le_of_lipschitz {φ : ℝ → ℝ} {e₀ e₁ e₂ v M : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v) (hM : 0 ≤ M)
    (hφslope : ∀ x y, |φ x - φ y| ≤ M * |x - y|)
    (he₀ : 0 ≤ e₀) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc (min 1 v) (max 1 v))
    (hy : y ∈ Icc (min 1 v) (max 1 v)) :
    dist (selfRoomMap φ e₀ e₁ e₂ v x) (selfRoomMap φ e₀ e₁ e₂ v y) ≤
      (e₀ * (|v - 1| * |e₁ - e₂| * (M / (min 1 v * Real.log 2)))) * dist x y := by
  exact dist_selfRoomMap_le_of_levelReadingLipschitzOn hφ he₀ he₁ he₂
    (levelReadingLipschitzOn_of_lipschitz hv hM hφslope) hx hy

/-- The explicit slope bound is a sufficient uniqueness condition, with no
steady-uniqueness hypothesis and no contraction assumption away from the
invariant interval. -/
theorem selfRoomMap_fixedPoint_unique_of_lipschitz
    {φ : ℝ → ℝ} {e₀ e₁ e₂ v M : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v) (hM : 0 ≤ M)
    (hφslope : ∀ x y, |φ x - φ y| ≤ M * |x - y|)
    (he₀0 : 0 ≤ e₀) (he₀1 : e₀ ≤ 1) (he₁1 : e₁ ≤ 1) (he₂1 : e₂ ≤ 1)
    (hK1 : e₀ * (|v - 1| * |e₁ - e₂| * (M / (min 1 v * Real.log 2))) < 1)
    {x y : ℝ} (hfx : IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) x)
    (hfy : IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) y) : x = y := by
  have ha : 0 < min (1 : ℝ) v := lt_min zero_lt_one hv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ M / (min 1 v * Real.log 2) :=
    div_nonneg hM (mul_nonneg ha.le hlog2.le)
  have hK0 : 0 ≤ e₀ * (|v - 1| * |e₁ - e₂| * (M / (min 1 v * Real.log 2))) :=
    mul_nonneg he₀0 (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL0)
  apply selfRoomMap_fixedPoint_unique_of_contractionOn_interval
    hφ hv he₀0 he₀1 he₁1 he₂1 hK0 hK1 ?_ hfx hfy
  intro x hx y hy
  exact dist_selfRoomMap_le_of_lipschitz hφ hv hM hφslope he₀0 he₁1 he₂1 hx hy

/-! ### Transfer to the coupled policy/level system -/

/-- Interval-only scalar contraction gives uniqueness of coupled levels on all
places and of the policy at the move situation. -/
theorem moveCoupled_unique_on_places_of_contractionOn_interval
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc (min 1 v) (max 1 v), ∀ y ∈ Icc (min 1 v) (max 1 v),
      dist (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x)
        (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y) ≤
        K * dist x y)
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧ ∀ a, p home a = p' home a := by
  apply moveCoupled_unique_on_places_of_scalar_unique hφ hd₁ hd₂ ?_ hc hc'
  intro x y _hx _hy hfx hfy
  exact selfRoomMap_fixedPoint_unique_of_contractionOn_interval hφ hv
    (expFactor_pos _ _).le (expFactor_one_le_one hd₀)
    (expFactor_one_le_one hd₁) (expFactor_one_le_one hd₂)
    hK0 hK1 hcontract hfx hfy

/-- The explicit level-slope criterion lifts directly to coupled policy/level
uniqueness for nonnegative durations and a positive edge value. -/
theorem moveCoupled_unique_on_places_of_lipschitz
    {φ : ℝ → ℝ} {d₁ d₂ d₀ v M : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v) (hM : 0 ≤ M)
    (hφslope : ∀ x y, |φ x - φ y| ≤ M * |x - y|)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hK1 : expFactor 1 d₀ *
      (|v - 1| * |expFactor 1 d₁ - expFactor 1 d₂| *
        (M / (min 1 v * Real.log 2))) < 1)
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧ ∀ a, p home a = p' home a := by
  apply moveCoupled_unique_on_places_of_scalar_unique hφ hd₁ hd₂ ?_ hc hc'
  intro x y _hx _hy hfx hfy
  exact selfRoomMap_fixedPoint_unique_of_lipschitz hφ hv hM hφslope
    (expFactor_pos _ _).le (expFactor_one_le_one hd₀)
    (expFactor_one_le_one hd₁) (expFactor_one_le_one hd₂) hK1 hfx hfy

/-! ### A nonconstant clipped-affine example with positive durations -/

section ClippedAffineExample

open SafeAgents.OpenHier.LevelReadingDiscontinuous

/-- A continuous, nonconstant probability law with global slope `1 / 2`. -/
noncomputable def clippedHalf (x : ℝ) : ℝ := max 0 (min 1 (1 / 2 + x / 2))

theorem clippedHalf_mem_Icc (x : ℝ) : clippedHalf x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- The clipped affine law is globally `1 / 2`-Lipschitz. -/
theorem lipschitzWith_clippedHalf : LipschitzWith (1 / 2 : NNReal) clippedHalf := by
  have haff : LipschitzWith (1 / 2 : NNReal) (fun x : ℝ => 1 / 2 + x / 2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    norm_num [Real.dist_eq]
    rw [show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div]
    linarith
  change LipschitzWith (1 / 2 : NNReal)
    (fun x : ℝ => max 0 (min 1 (1 / 2 + x / 2)))
  exact (haff.const_min 1).const_max 0

theorem continuous_clippedHalf : Continuous clippedHalf :=
  lipschitzWith_clippedHalf.continuous

/-- The example is genuinely level-dependent, not a constant-reading special case. -/
theorem clippedHalf_nonconstant : clippedHalf 0 ≠ clippedHalf 1 := by
  norm_num [clippedHalf]

theorem clippedHalf_abs_sub_le (x y : ℝ) :
    |clippedHalf x - clippedHalf y| ≤ (1 / 2 : ℝ) * |x - y| := by
  have h := lipschitzWith_clippedHalf.dist_le_mul x y
  simpa [Real.dist_eq] using h

/-- The standard elementary lower bound `2 / 3 ≤ log 2`. -/
theorem two_thirds_le_log_two : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The explicit contraction constant for the concrete room map. -/
noncomputable def clippedContractionConstant : ℝ := 1 / (32 * Real.log 2)

theorem clippedContractionConstant_nonneg : 0 ≤ clippedContractionConstant := by
  unfold clippedContractionConstant
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem clippedContractionConstant_lt_one : clippedContractionConstant < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold clippedContractionConstant
  rw [div_lt_one (by positivity : 0 < 32 * Real.log 2)]
  nlinarith [two_thirds_le_log_two]

/-- On `[1,2]`, the concrete nonconstant room map has the stated explicit
contraction bound. -/
theorem dist_selfRoomMap_clippedHalf_le {x y : ℝ}
    (hx : x ∈ Icc (1 : ℝ) 2) (hy : y ∈ Icc (1 : ℝ) 2) :
    dist (selfRoomMap clippedHalf (1 / 4) (1 / 2) (1 / 4) 2 x)
      (selfRoomMap clippedHalf (1 / 4) (1 / 2) (1 / 4) 2 y) ≤
        clippedContractionConstant * dist x y := by
  have h := dist_selfRoomMap_le_of_lipschitz
    (φ := clippedHalf) (e₀ := (1 / 4 : ℝ)) (e₁ := (1 / 2 : ℝ))
    (e₂ := (1 / 4 : ℝ)) (v := (2 : ℝ)) (M := (1 / 2 : ℝ))
    clippedHalf_mem_Icc (by norm_num) (by norm_num) clippedHalf_abs_sub_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_eq_left] at hx ⊢; exact hx)
    (by norm_num [min_eq_left] at hy ⊢; exact hy)
  norm_num [clippedContractionConstant, min_eq_left] at h ⊢
  convert h using 1 <;> ring

/-- All fixed points of the concrete scalar room map coincide. -/
theorem selfRoomMap_clippedHalf_fixedPoint_unique {x y : ℝ}
    (hfx : IsFixedPt (selfRoomMap clippedHalf (1 / 4) (1 / 2) (1 / 4) 2) x)
    (hfy : IsFixedPt (selfRoomMap clippedHalf (1 / 4) (1 / 2) (1 / 4) 2) y) : x = y := by
  apply selfRoomMap_fixedPoint_unique_of_contractionOn_interval
    clippedHalf_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    clippedContractionConstant_nonneg clippedContractionConstant_lt_one ?_ hfx hfy
  intro x hx y hy
  norm_num [min_eq_left] at hx hy ⊢
  exact dist_selfRoomMap_clippedHalf_le hx hy

end ClippedAffineExample

end SafeAgents.OpenHier.IntervalSlopeUnique
