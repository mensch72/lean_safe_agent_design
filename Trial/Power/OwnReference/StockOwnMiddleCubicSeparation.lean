import Trial.Power.OwnReference.StockOwnMiddleCubicDiscriminant

/-!
# Quantitative separation of the middle-regime cubic roots

For three ordered roots in an interval of length `R`, the discriminant is at
most either adjacent root gap squared times `R ^ 4`.  Taking square roots gives
an explicit lower bound on both adjacent gaps.  We specialise this to the
own-loss cubic at strength `2 * log 2`, using the middle-regime loss interval,
and then transport the bound to hold probabilities.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicDiscriminant

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Multiplicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta

variable {γh ζ γr η x y z : ℝ}

/-- At three ordered roots of a monic cubic, the derivative is positive at the
outer roots and negative at the middle root. -/
theorem monicCubic_deriv_signs_of_three_ordered_roots
    {A B C u v w : ℝ}
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (huv : u < v) (hvw : v < w) :
    0 < 3 * u ^ 2 + 2 * A * u + B ∧
      3 * v ^ 2 + 2 * A * v + B < 0 ∧
      0 < 3 * w ^ 2 + 2 * A * w + B := by
  have huw : u < w := huv.trans hvw
  obtain ⟨hsum, hpair, _⟩ := monicCubic_vieta_of_three_distinct_roots
    hu hv hw huv.ne huw.ne hvw.ne
  have hA : A = -(u + v + w) := by linarith
  have hB : B = u * v + u * w + v * w := hpair.symm
  rw [hA, hB]
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < (u - v) * (u - w) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr huv) (sub_neg.mpr huw)
    nlinarith
  · have hneg : (v - u) * (v - w) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr huv) (sub_neg.mpr hvw)
    nlinarith
  · have hpos : 0 < (w - u) * (w - v) :=
      mul_pos (sub_pos.mpr huw) (sub_pos.mpr hvw)
    nlinarith

/-- For three ordered roots of a monic cubic in an interval of length `R`, the
discriminant is bounded by either adjacent gap squared times `R ^ 4`. -/
theorem monicCubicDiscriminant_le_adjacent_gap_sq_mul_interval_length_pow_four
    {A B C l r u v w : ℝ}
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (hum : u ∈ Set.Icc l r) (hvm : v ∈ Set.Icc l r) (hwm : w ∈ Set.Icc l r)
    (huv : u < v) (hvw : v < w) :
    monicCubicDiscriminant A B C ≤ (v - u) ^ 2 * (r - l) ^ 4 ∧
      monicCubicDiscriminant A B C ≤ (w - v) ^ 2 * (r - l) ^ 4 := by
  have huw : u < w := huv.trans hvw
  have hR : 0 ≤ r - l := sub_nonneg.mpr (hum.1.trans hum.2)
  have h₁ : 0 ≤ v - u := sub_nonneg.mpr huv.le
  have h₂ : 0 ≤ w - v := sub_nonneg.mpr hvw.le
  have h₃ : 0 ≤ w - u := sub_nonneg.mpr huw.le
  have h₁R : v - u ≤ r - l := by linarith [hum.1, hvm.2]
  have h₂R : w - v ≤ r - l := by linarith [hvm.1, hwm.2]
  have h₃R : w - u ≤ r - l := by linarith [hum.1, hwm.2]
  have hs₁ : (v - u) ^ 2 ≤ (r - l) ^ 2 := (sq_le_sq₀ h₁ hR).2 h₁R
  have hs₂ : (w - v) ^ 2 ≤ (r - l) ^ 2 := (sq_le_sq₀ h₂ hR).2 h₂R
  have hs₃ : (w - u) ^ 2 ≤ (r - l) ^ 2 := (sq_le_sq₀ h₃ hR).2 h₃R
  rw [monicCubicDiscriminant_eq_root_product hu hv hw huv.ne huw.ne hvw.ne]
  constructor
  · calc
      (u - v) ^ 2 * (u - w) ^ 2 * (v - w) ^ 2 =
          (v - u) ^ 2 * ((w - v) ^ 2 * (w - u) ^ 2) := by ring
      _ ≤ (v - u) ^ 2 * ((r - l) ^ 2 * (r - l) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul hs₂ hs₃ (sq_nonneg _) (sq_nonneg _)
      _ = (v - u) ^ 2 * (r - l) ^ 4 := by ring
  · calc
      (u - v) ^ 2 * (u - w) ^ 2 * (v - w) ^ 2 =
          (w - v) ^ 2 * ((v - u) ^ 2 * (w - u) ^ 2) := by ring
      _ ≤ (w - v) ^ 2 * ((r - l) ^ 2 * (r - l) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul hs₁ hs₃ (sq_nonneg _) (sq_nonneg _)
      _ = (w - v) ^ 2 * (r - l) ^ 4 := by ring

/-- Explicit square-root separation of both adjacent gaps of three ordered
monic-cubic roots in a nondegenerate interval. -/
theorem sqrt_monicCubicDiscriminant_div_interval_length_sq_le_adjacent_gaps
    {A B C l r u v w : ℝ}
    (hu : u ^ 3 + A * u ^ 2 + B * u + C = 0)
    (hv : v ^ 3 + A * v ^ 2 + B * v + C = 0)
    (hw : w ^ 3 + A * w ^ 2 + B * w + C = 0)
    (hum : u ∈ Set.Icc l r) (hvm : v ∈ Set.Icc l r) (hwm : w ∈ Set.Icc l r)
    (hlr : l < r) (huv : u < v) (hvw : v < w) :
    Real.sqrt (monicCubicDiscriminant A B C) / (r - l) ^ 2 ≤ v - u ∧
      Real.sqrt (monicCubicDiscriminant A B C) / (r - l) ^ 2 ≤ w - v := by
  have hR : 0 < r - l := sub_pos.mpr hlr
  have h := monicCubicDiscriminant_le_adjacent_gap_sq_mul_interval_length_pow_four
    hu hv hw hum hvm hwm huv hvw
  have hsqrt₁ : Real.sqrt (monicCubicDiscriminant A B C) ≤
      (v - u) * (r - l) ^ 2 := by
    apply (Real.sqrt_le_left (mul_nonneg (sub_nonneg.mpr huv.le) (sq_nonneg _))).2
    convert h.1 using 1
    ring
  have hsqrt₂ : Real.sqrt (monicCubicDiscriminant A B C) ≤
      (w - v) * (r - l) ^ 2 := by
    apply (Real.sqrt_le_left (mul_nonneg (sub_nonneg.mpr hvw.le) (sq_nonneg _))).2
    convert h.2 using 1
    ring
  constructor
  · exact (div_le_iff₀ (pow_pos hR 2)).2 hsqrt₁
  · exact (div_le_iff₀ (pow_pos hR 2)).2 hsqrt₂

/-- The square-root discriminant bounds both adjacent own-loss gaps for three
ordered middle-regime fixed points.  The loss interval length is
`stockUseTailLoss - stockHoldTailLoss`. -/
theorem stockMiddleFixedPoint_sqrt_discriminant_div_le_min_loss_gap
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    Real.sqrt (stockMiddleLossCubicDiscriminant γh ζ γr η) /
        (stockUseTailLoss γr - stockHoldTailLoss γh ζ γr η) ^ 2 ≤
      min (stockOwnLoss γh ζ γr η x - stockOwnLoss γh ζ γr η y)
        (stockOwnLoss γh ζ γr η y - stockOwnLoss γh ζ γr η z) := by
  let H := stockHoldLoss γh ζ γr η
  let U := stockUseLoss γh ζ γr η
  let V := stockUseTailLoss γr
  let T := stockHoldTailLoss γh ζ γr η
  let Lx := stockOwnLoss γh ζ γr η x
  let Ly := stockOwnLoss γh ζ γr η y
  let Lz := stockOwnLoss γh ζ γr η z
  have hroot (t : ℝ) (ht : stockMiddleFixedPoint γh ζ γr η t) :
      stockOwnLoss γh ζ γr η t ^ 3 + (-U) * stockOwnLoss γh ζ γr η t ^ 2 +
        V ^ 2 * stockOwnLoss γh ζ γr η t + (-(H * V ^ 2)) = 0 := by
    have h0 := stockMiddleLossCubic_eq_zero_of_stockMiddleFixedPoint
      hγh.le hγr.le ht
    dsimp [stockMiddleLossCubic] at h0
    dsimp [H, U, V]
    linear_combination h0
  have hanti := stockOwnLoss_strictAnti hγh hθ hγr
  have hzy : Lz < Ly := hanti hyz
  have hyx : Ly < Lx := hanti hxy
  have hTV : T < V := stockHoldTailLoss_lt_useTailLoss hγh hθ hγr.le
  have hbounds := sqrt_monicCubicDiscriminant_div_interval_length_sq_le_adjacent_gaps
    (hroot z hz) (hroot y hy) (hroot x hx)
    (show Lz ∈ Set.Icc T V from ⟨hz.2.1.le, hz.2.2.le⟩)
    (show Ly ∈ Set.Icc T V from ⟨hy.2.1.le, hy.2.2.le⟩)
    (show Lx ∈ Set.Icc T V from ⟨hx.2.1.le, hx.2.2.le⟩)
    hTV hzy hyx
  change Real.sqrt (stockMiddleLossCubicDiscriminant γh ζ γr η) / (V - T) ^ 2 ≤
    min (Lx - Ly) (Ly - Lz)
  change Real.sqrt (monicCubicDiscriminant (-U) (V ^ 2) (-(H * V ^ 2))) /
    (V - T) ^ 2 ≤ Ly - Lz ∧
      Real.sqrt (monicCubicDiscriminant (-U) (V ^ 2) (-(H * V ^ 2))) /
        (V - T) ^ 2 ≤ Lx - Ly at hbounds
  exact le_min hbounds.2 hbounds.1

/-- **Explicit separation in hold probability.**  For three ordered middle
fixed points, both adjacent probability gaps are at least the square root of
the own-loss cubic discriminant divided by
`(U - H) * (V - T) ^ 2`, where `U` and `H` are the pure use and hold losses,
`V` is the use-tail loss, and `T` is the hold-tail loss. -/
theorem stockMiddleFixedPoint_sqrt_discriminant_div_le_min_probability_gap
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hxy : x < y) (hyz : y < z)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z) :
    Real.sqrt (stockMiddleLossCubicDiscriminant γh ζ γr η) /
        ((stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) *
          (stockUseTailLoss γr - stockHoldTailLoss γh ζ γr η) ^ 2) ≤
      min (y - x) (z - y) := by
  let H := stockHoldLoss γh ζ γr η
  let U := stockUseLoss γh ζ γr η
  let V := stockUseTailLoss γr
  let T := stockHoldTailLoss γh ζ γr η
  let Lx := stockOwnLoss γh ζ γr η x
  let Ly := stockOwnLoss γh ζ γr η y
  let Lz := stockOwnLoss γh ζ γr η z
  have hHU : H < U := stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hTV : T < V := stockHoldTailLoss_lt_useTailLoss hγh hθ hγr.le
  have hD : 0 < U - H := sub_pos.mpr hHU
  have hR : 0 < (V - T) ^ 2 := pow_pos (sub_pos.mpr hTV) 2
  have hloss := stockMiddleFixedPoint_sqrt_discriminant_div_le_min_loss_gap
    hγh hθ hγr hxy hyz hx hy hz
  have hgap_yx : Lx - Ly = (U - H) * (y - x) := by
    dsimp [Lx, Ly, U, H]
    unfold stockOwnLoss
    ring
  have hgap_zy : Ly - Lz = (U - H) * (z - y) := by
    dsimp [Ly, Lz, U, H]
    unfold stockOwnLoss
    ring
  change Real.sqrt (stockMiddleLossCubicDiscriminant γh ζ γr η) /
    ((U - H) * (V - T) ^ 2) ≤ min (y - x) (z - y)
  change Real.sqrt (stockMiddleLossCubicDiscriminant γh ζ γr η) / (V - T) ^ 2 ≤
    min (Lx - Ly) (Ly - Lz) at hloss
  have hloss_yx := hloss.trans (min_le_left (Lx - Ly) (Ly - Lz))
  have hloss_zy := hloss.trans (min_le_right (Lx - Ly) (Ly - Lz))
  have h_yx : Real.sqrt (stockMiddleLossCubicDiscriminant γh ζ γr η) /
      ((U - H) * (V - T) ^ 2) ≤ y - x := by
    apply (div_le_iff₀ (mul_pos hD hR)).2
    have h := (div_le_iff₀ hR).1 hloss_yx
    rw [hgap_yx] at h
    convert h using 1
    ring
  have h_zy : Real.sqrt (stockMiddleLossCubicDiscriminant γh ζ γr η) /
      ((U - H) * (V - T) ^ 2) ≤ z - y := by
    apply (div_le_iff₀ (mul_pos hD hR)).2
    have h := (div_le_iff₀ hR).1 hloss_zy
    rw [hgap_zy] at h
    convert h using 1
    ring
  exact le_min h_yx h_zy

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicDiscriminant
