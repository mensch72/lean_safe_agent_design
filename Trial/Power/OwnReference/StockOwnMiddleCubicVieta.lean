import Trial.Power.OwnReference.StockOwnMultiplicity

/-!
# Vieta identities for the middle-regime cubic at strength `2 * log 2`

At strength `2 * log 2`, the middle-regime fixed points are the roots of an
explicit cubic.  This file extracts the symmetric root identities (Vieta
relations) both in the hold probability `x` and in the corresponding own loss
`L = stockOwnLoss ... x`, and records their immediate consequences.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Multiplicity

variable {γh ζ γr η x y z : ℝ}

/-- Vieta's relations for three distinct roots of a monic cubic. -/
theorem monicCubic_vieta_of_three_distinct_roots {b c d u v w : ℝ}
    (hu : u ^ 3 + b * u ^ 2 + c * u + d = 0)
    (hv : v ^ 3 + b * v ^ 2 + c * v + d = 0)
    (hw : w ^ 3 + b * w ^ 2 + c * w + d = 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    u + v + w = -b ∧
      u * v + u * w + v * w = c ∧
      u * v * w = -d := by
  let Q : ℝ → ℝ := fun t => t ^ 2 + t * u + u ^ 2 + b * (t + u) + c
  have hfactor : ∀ t, t ^ 3 + b * t ^ 2 + c * t + d -
      (u ^ 3 + b * u ^ 2 + c * u + d) = (t - u) * Q t := by
    intro t
    dsimp [Q]
    ring
  have hQv : Q v = 0 := by
    have h := hfactor v
    rw [hu, hv] at h
    have hprod : (v - u) * Q v = 0 := by
      simpa using h.symm
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm huv))
  have hQw : Q w = 0 := by
    have h := hfactor w
    rw [hu, hw] at h
    have hprod : (w - u) * Q w = 0 := by
      simpa using h.symm
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm huw))
  have hsum : u + v + w + b = 0 := by
    have hdiff : (w - v) * (w + v + u + b) = 0 := by
      calc
        (w - v) * (w + v + u + b) = Q w - Q v := by
          dsimp [Q]
          ring
        _ = 0 := by simp [hQv, hQw]
    have hraw : w + v + u + b = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Ne.symm hvw))
    linarith
  have hsum' : u + v + w = -b := by linarith
  have hpair : u * v + u * w + v * w = c := by
    dsimp [Q] at hQv
    have hlin : v ^ 2 + v * u + u ^ 2 + b * (v + u) + c -
        (u + v) * (u + v + w + b) =
        c - (u * v + u * w + v * w) := by ring
    rw [hQv, hsum] at hlin
    linarith
  have hu' : u ^ 3 + (-(u + v + w)) * u ^ 2 +
      (u * v + u * w + v * w) * u + d = 0 := by
    simpa [hsum', hpair] using hu
  have hprod : u * v * w = -d := by
    have hcubic : u * v * w + d = 0 := by
      linear_combination hu'
    linarith
  exact ⟨hsum', hpair, hprod⟩

/-- The monic cubic satisfied by the own loss of a middle-regime fixed point
at strength `2 * log 2`:
`L^3 - U L^2 + V^2 L - H V^2 = 0`, where `U = stockUseLoss`,
`V = stockUseTailLoss`, and `H = stockHoldLoss`. -/
noncomputable def stockMiddleLossCubic (γh ζ γr η L : ℝ) : ℝ :=
  L ^ 3 - stockUseLoss γh ζ γr η * L ^ 2 +
    (stockUseTailLoss γr) ^ 2 * L -
      stockHoldLoss γh ζ γr η * (stockUseTailLoss γr) ^ 2

/-- A middle-regime fixed point at strength `2 * log 2` makes its own loss a
root of `stockMiddleLossCubic`. -/
theorem stockMiddleLossCubic_eq_zero_of_stockMiddleFixedPoint
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    (hx : stockMiddleFixedPoint γh ζ γr η x) :
    stockMiddleLossCubic γh ζ γr η (stockOwnLoss γh ζ γr η x) = 0 := by
  have hC := stockMiddleCubic_eq_zero_of_middleFixedPoint hγh hγr hx
  have hlin : stockMiddleLossCubic γh ζ γr η (stockOwnLoss γh ζ γr η x) =
      -(stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) *
        stockMiddleCubic γh ζ γr η x := by
    unfold stockMiddleLossCubic stockMiddleCubic stockOwnLoss
    ring
  rw [hlin, hC, mul_zero]

/-- **Vieta relations in the own loss.**  For three distinct middle-regime
fixed points at strength `2 * log 2`, their own losses are roots of the monic
cubic from `stockMiddleLossCubic`; hence their sum is the pure-use loss `U`,
their pairwise-product sum is `V^2`, and their product is `H V^2`. -/
theorem stockMiddleFixedPoint_three_loss_vieta
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    stockOwnLoss γh ζ γr η x + stockOwnLoss γh ζ γr η y +
        stockOwnLoss γh ζ γr η z = stockUseLoss γh ζ γr η ∧
      stockOwnLoss γh ζ γr η x * stockOwnLoss γh ζ γr η y +
          stockOwnLoss γh ζ γr η x * stockOwnLoss γh ζ γr η z +
          stockOwnLoss γh ζ γr η y * stockOwnLoss γh ζ γr η z =
        (stockUseTailLoss γr) ^ 2 ∧
      stockOwnLoss γh ζ γr η x * stockOwnLoss γh ζ γr η y *
          stockOwnLoss γh ζ γr η z =
        stockHoldLoss γh ζ γr η * (stockUseTailLoss γr) ^ 2 := by
  let H := stockHoldLoss γh ζ γr η
  let U := stockUseLoss γh ζ γr η
  let V := stockUseTailLoss γr
  let Lx := stockOwnLoss γh ζ γr η x
  let Ly := stockOwnLoss γh ζ γr η y
  let Lz := stockOwnLoss γh ζ γr η z
  have hHU : H < U := stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hroot (t : ℝ) (ht : stockMiddleFixedPoint γh ζ γr η t) :
      stockOwnLoss γh ζ γr η t ^ 3 + (-U) * stockOwnLoss γh ζ γr η t ^ 2 +
        V ^ 2 * stockOwnLoss γh ζ γr η t + (-(H * V ^ 2)) = 0 := by
    have h0 := stockMiddleLossCubic_eq_zero_of_stockMiddleFixedPoint hγh.le hγr.le ht
    dsimp [stockMiddleLossCubic] at h0
    dsimp [H, U, V]
    linarith
  have hu : Lx ^ 3 + (-U) * Lx ^ 2 + V ^ 2 * Lx + (-(H * V ^ 2)) = 0 := by
    simpa [Lx, H, U, V] using hroot x hx
  have hv : Ly ^ 3 + (-U) * Ly ^ 2 + V ^ 2 * Ly + (-(H * V ^ 2)) = 0 := by
    simpa [Ly, H, U, V] using hroot y hy
  have hw : Lz ^ 3 + (-U) * Lz ^ 2 + V ^ 2 * Lz + (-(H * V ^ 2)) = 0 := by
    simpa [Lz, H, U, V] using hroot z hz
  have hdistinct : ∀ {a b : ℝ}, a ≠ b →
      stockOwnLoss γh ζ γr η a ≠ stockOwnLoss γh ζ γr η b := by
    intro a b hab heq
    have hlin : stockOwnLoss γh ζ γr η a - stockOwnLoss γh ζ γr η b =
        (a - b) * (H - U) := by
      dsimp [H, U]
      unfold stockOwnLoss
      ring
    rw [heq, sub_self] at hlin
    have hz : (a - b) * (H - U) = 0 := hlin.symm
    have hab0 : a - b = 0 :=
      (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hHU.ne)
    exact hab (sub_eq_zero.mp hab0)
  have hLxy : Lx ≠ Ly := by
    simpa [Lx, Ly] using hdistinct hxy
  have hLxz : Lx ≠ Lz := by
    simpa [Lx, Lz] using hdistinct hxz
  have hLyz : Ly ≠ Lz := by
    simpa [Ly, Lz] using hdistinct hyz
  have hV := monicCubic_vieta_of_three_distinct_roots
    (b := -U) (c := V ^ 2) (d := -(H * V ^ 2)) hu hv hw hLxy hLxz hLyz
  refine ⟨?_, ?_, ?_⟩
  · linarith [hV.1]
  · exact hV.2.1
  · linarith [hV.2.2]

/-- **Vieta relations in the hold probability.**  For three distinct
middle-regime fixed points at strength `2 * log 2`, their sum, pairwise-product
sum and product are explicit rational functions of the pure hold loss `H`,
pure use loss `U`, and the use-tail loss `V = stockUseTailLoss`. -/
theorem stockMiddleFixedPoint_three_vieta
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + y + z =
        2 * stockUseLoss γh ζ γr η /
          (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ∧
      x * y + x * z + y * z =
        (stockUseLoss γh ζ γr η ^ 2 + (stockUseTailLoss γr) ^ 2) /
          (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 ∧
      x * y * z =
        (stockUseTailLoss γr) ^ 2 /
          (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 := by
  let H := stockHoldLoss γh ζ γr η
  let U := stockUseLoss γh ζ γr η
  let V := stockUseTailLoss γr
  let b := 2 * U * (H - U) / (H - U) ^ 2
  let c := (U ^ 2 + V ^ 2) / (H - U) ^ 2
  let d := -(V ^ 2) / (H - U) ^ 2
  have hHU : H < U := stockHoldLoss_lt_stockUseLoss hγh hθ hγr
  have hdiff : H - U ≠ 0 := sub_ne_zero.mpr hHU.ne
  have hroot (t : ℝ) (ht : stockMiddleFixedPoint γh ζ γr η t) :
      t ^ 3 + b * t ^ 2 + c * t + d = 0 := by
    have h0 := stockMiddleFixedPoint_monic_eq_zero hγh hθ hγr ht
    simpa [b, c, d, H, U, V] using h0
  have hxr := hroot x hx
  have hyr := hroot y hy
  have hzr := hroot z hz
  have hv := monicCubic_vieta_of_three_distinct_roots
    (b := b) (c := c) (d := d) hxr hyr hzr hxy hxz hyz
  have hUdiff : U - H ≠ 0 := sub_ne_zero.mpr hHU.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hsum : x + y + z = -b := hv.1
    dsimp [b, H, U] at hsum ⊢
    field_simp [hUdiff] at hsum ⊢
    have hneg : -(2 * U / (H - U)) = 2 * U / (U - H) := by
      have hHU' : H - U = -(U - H) := by ring
      rw [hHU']
      field_simp [hUdiff]
    linarith [hsum, hneg]
  · have hpair : x * y + x * z + y * z = c := hv.2.1
    dsimp [c, H, U, V] at hpair ⊢
    have hsquare : (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2 =
        (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 := by ring
    rw [hsquare] at hpair
    exact hpair
  · have hprod : x * y * z = -d := hv.2.2
    dsimp [d, H, U, V] at hprod ⊢
    have hsquare : (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 2 =
        (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 := by ring
    rw [hsquare] at hprod
    rw [show -(-stockUseTailLoss γr ^ 2 / (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2)
        = stockUseTailLoss γr ^ 2 / (stockUseLoss γh ζ γr η - stockHoldLoss γh ζ γr η) ^ 2 by ring] at hprod
    exact hprod

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
