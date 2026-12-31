import Trial.Power.OwnReference.StockOwnMiddleCubicVieta

/-!
# Discriminant of the middle-regime own-loss cubic

For three distinct roots, the discriminant of a monic cubic is the product of
the squared pairwise root gaps.  Specialising this identity to the own-loss
cubic at strength `2 * log 2` gives an explicit coefficient formula and a
strict positivity certificate for three distinct middle-regime fixed points.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicDiscriminant

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Multiplicity
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta

variable {γh ζ γr η x y z : ℝ}

/-- The discriminant of `t ^ 3 + b * t ^ 2 + c * t + d`. -/
def monicCubicDiscriminant (b c d : ℝ) : ℝ :=
  b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d

/-- For three distinct roots of a monic cubic, its discriminant is the product
of the squared pairwise root gaps. -/
theorem monicCubicDiscriminant_eq_root_product {b c d u v w : ℝ}
    (hu : u ^ 3 + b * u ^ 2 + c * u + d = 0)
    (hv : v ^ 3 + b * v ^ 2 + c * v + d = 0)
    (hw : w ^ 3 + b * w ^ 2 + c * w + d = 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    monicCubicDiscriminant b c d =
      (u - v) ^ 2 * (u - w) ^ 2 * (v - w) ^ 2 := by
  obtain ⟨hsum, hpair, hprod⟩ :=
    monicCubic_vieta_of_three_distinct_roots hu hv hw huv huw hvw
  have hb : b = -(u + v + w) := by linarith
  have hc : c = u * v + u * w + v * w := hpair.symm
  have hd : d = -(u * v * w) := by linarith
  unfold monicCubicDiscriminant
  rw [hb, hc, hd]
  ring

/-- Three distinct roots of a monic cubic force its discriminant to be
strictly positive. -/
theorem monicCubicDiscriminant_pos_of_three_distinct_roots {b c d u v w : ℝ}
    (hu : u ^ 3 + b * u ^ 2 + c * u + d = 0)
    (hv : v ^ 3 + b * v ^ 2 + c * v + d = 0)
    (hw : w ^ 3 + b * w ^ 2 + c * w + d = 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    0 < monicCubicDiscriminant b c d := by
  rw [monicCubicDiscriminant_eq_root_product hu hv hw huv huw hvw]
  exact mul_pos
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr huw)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hvw))

/-- The discriminant of the monic own-loss cubic
`L ^ 3 - U * L ^ 2 + V ^ 2 * L - H * V ^ 2`. -/
noncomputable def stockMiddleLossCubicDiscriminant (γh ζ γr η : ℝ) : ℝ :=
  monicCubicDiscriminant (-stockUseLoss γh ζ γr η) (stockUseTailLoss γr ^ 2)
    (-(stockHoldLoss γh ζ γr η * stockUseTailLoss γr ^ 2))

/-- Explicit coefficient form of the own-loss cubic discriminant. -/
theorem stockMiddleLossCubicDiscriminant_eq_coefficients :
    stockMiddleLossCubicDiscriminant γh ζ γr η =
      stockUseLoss γh ζ γr η ^ 2 * stockUseTailLoss γr ^ 4 -
        4 * stockUseTailLoss γr ^ 6 -
        4 * stockUseLoss γh ζ γr η ^ 3 * stockHoldLoss γh ζ γr η *
          stockUseTailLoss γr ^ 2 -
        27 * stockHoldLoss γh ζ γr η ^ 2 * stockUseTailLoss γr ^ 4 +
        18 * stockUseLoss γh ζ γr η * stockHoldLoss γh ζ γr η *
          stockUseTailLoss γr ^ 4 := by
  unfold stockMiddleLossCubicDiscriminant monicCubicDiscriminant
  ring

/-- The own-loss cubic discriminant is the product of the squared gaps between
the own losses of three distinct middle-regime fixed points. -/
theorem stockMiddleLossCubicDiscriminant_eq_loss_root_product
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    stockMiddleLossCubicDiscriminant γh ζ γr η =
      (stockOwnLoss γh ζ γr η x - stockOwnLoss γh ζ γr η y) ^ 2 *
        (stockOwnLoss γh ζ γr η x - stockOwnLoss γh ζ γr η z) ^ 2 *
        (stockOwnLoss γh ζ γr η y - stockOwnLoss γh ζ γr η z) ^ 2 := by
  have hinj := (stockOwnLoss_strictAnti hγh hθ hγr).injective
  have hLxy : stockOwnLoss γh ζ γr η x ≠ stockOwnLoss γh ζ γr η y := hinj.ne hxy
  have hLxz : stockOwnLoss γh ζ γr η x ≠ stockOwnLoss γh ζ γr η z := hinj.ne hxz
  have hLyz : stockOwnLoss γh ζ γr η y ≠ stockOwnLoss γh ζ γr η z := hinj.ne hyz
  have hroot (t : ℝ) (ht : stockMiddleFixedPoint γh ζ γr η t) :
      stockOwnLoss γh ζ γr η t ^ 3 +
          (-stockUseLoss γh ζ γr η) * stockOwnLoss γh ζ γr η t ^ 2 +
          stockUseTailLoss γr ^ 2 * stockOwnLoss γh ζ γr η t +
          (-(stockHoldLoss γh ζ γr η * stockUseTailLoss γr ^ 2)) = 0 := by
    have h0 := stockMiddleLossCubic_eq_zero_of_stockMiddleFixedPoint
      hγh.le hγr.le ht
    unfold stockMiddleLossCubic at h0
    linear_combination h0
  unfold stockMiddleLossCubicDiscriminant
  exact monicCubicDiscriminant_eq_root_product
    (hroot x hx) (hroot y hy) (hroot z hz) hLxy hLxz hLyz

/-- In hold probabilities, the own-loss discriminant is `(H - U) ^ 6` times
the product of the squared pairwise gaps. -/
theorem stockMiddleLossCubicDiscriminant_eq_probability_root_product
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    stockMiddleLossCubicDiscriminant γh ζ γr η =
      (stockHoldLoss γh ζ γr η - stockUseLoss γh ζ γr η) ^ 6 *
        ((x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2) := by
  rw [stockMiddleLossCubicDiscriminant_eq_loss_root_product
    hγh hθ hγr hx hy hz hxy hxz hyz]
  unfold stockOwnLoss
  ring

/-- Three distinct middle-regime fixed points force the own-loss cubic
discriminant to be strictly positive. -/
theorem stockMiddleLossCubicDiscriminant_pos_of_three_distinct
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (hx : stockMiddleFixedPoint γh ζ γr η x)
    (hy : stockMiddleFixedPoint γh ζ γr η y)
    (hz : stockMiddleFixedPoint γh ζ γr η z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    0 < stockMiddleLossCubicDiscriminant γh ζ γr η := by
  rw [stockMiddleLossCubicDiscriminant_eq_loss_root_product
    hγh hθ hγr hx hy hz hxy hxz hyz]
  have hinj := (stockOwnLoss_strictAnti hγh hθ hγr).injective
  have hLxy : stockOwnLoss γh ζ γr η x ≠ stockOwnLoss γh ζ γr η y := hinj.ne hxy
  have hLxz : stockOwnLoss γh ζ γr η x ≠ stockOwnLoss γh ζ γr η z := hinj.ne hxz
  have hLyz : stockOwnLoss γh ζ γr η y ≠ stockOwnLoss γh ζ γr η z := hinj.ne hyz
  exact mul_pos
    (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hLxy))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hLxz)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hLyz))

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicDiscriminant
