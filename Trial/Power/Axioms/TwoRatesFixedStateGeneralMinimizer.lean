import Trial.Power.Axioms.TwoRatesFixedStateMinimizer

/-!
# The exact fixed-stock minimiser of the two-round value for every `θ > 0`

For `0 < a < 1`, `R > 0`, `g > 0` and `θ > 0`, put
`C = g * (1 - a) ^ θ` and `d = C ^ (1 / (θ + 1))`.  The stock-limited
two-round loss is `x ^ (-θ) + C * (R - x) ^ (-θ)`, whose unconstrained
minimum on `0 < x < R` is at `x = R / (1 + d)` with value
`(1 + d) ^ (θ + 1) / R ^ θ`.  If `a * (1 + d) ≤ 1` this point lies in the
stock-limited regime and is the global minimiser; otherwise the global
minimiser is the regime crossing `a * R`.

The proof uses a real-exponent tangent bound derived from weighted AM-GM,
which gives both the lower bound and strict monotonicity of the stock-limited
loss on `[R / (1 + d), R)`.
-/

namespace SafeAgents.TwoRates

open Set

/-- Weighted-AM-GM form of the tangent bound at `1` for `z ↦ z ^ θ`:
`z ^ θ * (θ + 1 - θ * z) ≤ 1` for `z > 0`. -/
theorem rpow_mul_one_sub_mul_le {θ z : ℝ} (hθ : 0 < θ) (hz : 0 < z) :
    z ^ θ * (θ + 1 - θ * z) ≤ 1 := by
  have hθ1 : 0 < θ + 1 := by linarith
  by_cases hB : 0 ≤ θ + 1 - θ * z
  · have hw1 : 0 ≤ θ / (θ + 1) := div_nonneg hθ.le hθ1.le
    have hw2 : 0 ≤ 1 / (θ + 1) := div_nonneg zero_le_one hθ1.le
    have hw : θ / (θ + 1) + 1 / (θ + 1) = 1 := by
      field_simp [hθ1.ne']
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := θ / (θ + 1)) (w₂ := 1 / (θ + 1))
      (p₁ := z) (p₂ := θ + 1 - θ * z)
      hw1 hw2 hz.le hB hw
    have hlin : θ / (θ + 1) * z + 1 / (θ + 1) * (θ + 1 - θ * z) = 1 := by
      field_simp [hθ1.ne']
      ring
    rw [hlin] at hgm
    have hbase : 0 ≤ z ^ (θ / (θ + 1)) * (θ + 1 - θ * z) ^ (1 / (θ + 1)) :=
      mul_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hB _)
    have hpow := Real.rpow_le_rpow hbase hgm hθ1.le
    have h1 : θ / (θ + 1) * (θ + 1) = θ := by
      field_simp [hθ1.ne']
    have h2 : 1 / (θ + 1) * (θ + 1) = 1 := by
      field_simp [hθ1.ne']
    have hpow2 : (z ^ (θ / (θ + 1)) * (θ + 1 - θ * z) ^ (1 / (θ + 1))) ^ (θ + 1) =
        z ^ θ * (θ + 1 - θ * z) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hB _),
        ← Real.rpow_mul hz.le, ← Real.rpow_mul hB, h1, h2, Real.rpow_one]
    rwa [hpow2, Real.one_rpow] at hpow
  · have hBneg : θ + 1 - θ * z < 0 := lt_of_not_ge hB
    have hzpos : 0 < z ^ θ := Real.rpow_pos_of_pos hz θ
    have : z ^ θ * (θ + 1 - θ * z) < 0 := mul_neg_of_pos_of_neg hzpos hBneg
    linarith

/-- Strict version of `rpow_mul_one_sub_mul_le` away from `z = 1`. -/
theorem rpow_mul_one_sub_mul_lt {θ z : ℝ} (hθ : 0 < θ) (hz : 0 < z) (hz1 : z ≠ 1) :
    z ^ θ * (θ + 1 - θ * z) < 1 := by
  have hθ1 : 0 < θ + 1 := by linarith
  by_cases hB : 0 ≤ θ + 1 - θ * z
  · have hw1pos : 0 < θ / (θ + 1) := div_pos hθ hθ1
    have hw2pos : 0 < 1 / (θ + 1) := div_pos zero_lt_one hθ1
    have hw1 : 0 ≤ θ / (θ + 1) := hw1pos.le
    have hw2 : 0 ≤ 1 / (θ + 1) := hw2pos.le
    have hw : θ / (θ + 1) + 1 / (θ + 1) = 1 := by
      field_simp [hθ1.ne']
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := θ / (θ + 1)) (w₂ := 1 / (θ + 1))
      (p₁ := z) (p₂ := θ + 1 - θ * z)
      hw1 hw2 hz.le hB hw
    have hlin : θ / (θ + 1) * z + 1 / (θ + 1) * (θ + 1 - θ * z) = 1 := by
      field_simp [hθ1.ne']
      ring
    rw [hlin] at hgm
    have hgm_lt : z ^ (θ / (θ + 1)) * (θ + 1 - θ * z) ^ (1 / (θ + 1)) < 1 := by
      rcases lt_or_eq_of_le hgm with h | h
      · exact h
      · exfalso
        have heq : z ^ (θ / (θ + 1)) * (θ + 1 - θ * z) ^ (1 / (θ + 1)) =
            θ / (θ + 1) * z + 1 / (θ + 1) * (θ + 1 - θ * z) := by
          rw [hlin]
          exact h
        have hp : z = θ + 1 - θ * z :=
          (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1pos hw2pos hz.le hB hw).1 heq
        have hmul : (θ + 1) * z = θ + 1 := by linarith
        have hzone : (θ + 1) * z = (θ + 1) * 1 := by simpa using hmul
        exact hz1 (mul_left_cancel₀ hθ1.ne' hzone)
    have hbase : 0 ≤ z ^ (θ / (θ + 1)) * (θ + 1 - θ * z) ^ (1 / (θ + 1)) :=
      mul_nonneg (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hB _)
    have hpow := Real.rpow_lt_rpow hbase hgm_lt hθ1
    have h1 : θ / (θ + 1) * (θ + 1) = θ := by
      field_simp [hθ1.ne']
    have h2 : 1 / (θ + 1) * (θ + 1) = 1 := by
      field_simp [hθ1.ne']
    have hpow2 : (z ^ (θ / (θ + 1)) * (θ + 1 - θ * z) ^ (1 / (θ + 1))) ^ (θ + 1) =
        z ^ θ * (θ + 1 - θ * z) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hz.le _) (Real.rpow_nonneg hB _),
        ← Real.rpow_mul hz.le, ← Real.rpow_mul hB, h1, h2, Real.rpow_one]
    rwa [hpow2, Real.one_rpow] at hpow
  · have hBneg : θ + 1 - θ * z < 0 := lt_of_not_ge hB
    have hzpos : 0 < z ^ θ := Real.rpow_pos_of_pos hz θ
    have : z ^ θ * (θ + 1 - θ * z) < 0 := mul_neg_of_pos_of_neg hzpos hBneg
    linarith

/-- The real-exponent tangent bound at `1`: `1 - θ * (z - 1) ≤ z ^ (-θ)`. -/
theorem one_sub_mul_le_rpow_neg {θ z : ℝ} (hθ : 0 < θ) (hz : 0 < z) :
    1 - θ * (z - 1) ≤ z ^ (-θ) := by
  have hzθ : 0 < z ^ θ := Real.rpow_pos_of_pos hz θ
  have hzneg : 0 < z ^ (-θ) := Real.rpow_pos_of_pos hz (-θ)
  have hprod := rpow_mul_one_sub_mul_le hθ hz
  have hmul := mul_le_mul_of_nonneg_right hprod hzneg.le
  have hzz : z ^ θ * z ^ (-θ) = 1 := by
    rw [← Real.rpow_add hz]
    simp
  have hleft : z ^ θ * (θ + 1 - θ * z) * z ^ (-θ) = θ + 1 - θ * z := by
    calc
      z ^ θ * (θ + 1 - θ * z) * z ^ (-θ) =
          (θ + 1 - θ * z) * (z ^ θ * z ^ (-θ)) := by ring
      _ = θ + 1 - θ * z := by rw [hzz, mul_one]
  have hright : 1 * z ^ (-θ) = z ^ (-θ) := one_mul _
  rw [hleft, hright] at hmul
  have : 1 - θ * (z - 1) = θ + 1 - θ * z := by ring
  rw [this]
  exact hmul

/-- Strict real-exponent tangent bound away from `z = 1`. -/
theorem one_sub_mul_lt_rpow_neg {θ z : ℝ} (hθ : 0 < θ) (hz : 0 < z) (hz1 : z ≠ 1) :
    1 - θ * (z - 1) < z ^ (-θ) := by
  have hzneg : 0 < z ^ (-θ) := Real.rpow_pos_of_pos hz (-θ)
  have hprod := rpow_mul_one_sub_mul_lt hθ hz hz1
  have hmul := mul_lt_mul_of_pos_right hprod hzneg
  have hzz : z ^ θ * z ^ (-θ) = 1 := by
    rw [← Real.rpow_add hz]
    simp
  have hleft : z ^ θ * (θ + 1 - θ * z) * z ^ (-θ) = θ + 1 - θ * z := by
    calc
      z ^ θ * (θ + 1 - θ * z) * z ^ (-θ) =
          (θ + 1 - θ * z) * (z ^ θ * z ^ (-θ)) := by ring
      _ = θ + 1 - θ * z := by rw [hzz, mul_one]
  have hright : 1 * z ^ (-θ) = z ^ (-θ) := one_mul _
  rw [hleft, hright] at hmul
  have : 1 - θ * (z - 1) = θ + 1 - θ * z := by ring
  rw [this]
  exact hmul

/-- Two-point form of the tangent bound. -/
theorem rpow_neg_sub_ge {θ s t : ℝ} (hθ : 0 < θ) (hs : 0 < s) (ht : 0 < t) :
    -θ * t ^ (-θ - 1) * (s - t) ≤ s ^ (-θ) - t ^ (-θ) := by
  have hz : 0 < s / t := div_pos hs ht
  have htan := one_sub_mul_le_rpow_neg hθ hz
  have htneg : 0 < t ^ (-θ) := Real.rpow_pos_of_pos ht (-θ)
  have hmul := mul_le_mul_of_nonneg_left htan htneg.le
  have hRHS : t ^ (-θ) * (s / t) ^ (-θ) = s ^ (-θ) := by
    rw [Real.div_rpow hs.le ht.le, div_eq_mul_inv]
    field_simp [(Real.rpow_pos_of_pos ht (-θ)).ne']
  have hLHS : t ^ (-θ) * (1 - θ * (s / t - 1)) =
      t ^ (-θ) - θ * t ^ (-θ - 1) * (s - t) := by
    rw [Real.rpow_sub_one ht.ne' (-θ)]
    field_simp [ht.ne']
  rw [hLHS, hRHS] at hmul
  linarith

/-- Strict two-point form of the tangent bound for `s ≠ t`. -/
theorem rpow_neg_sub_gt {θ s t : ℝ} (hθ : 0 < θ) (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    -θ * t ^ (-θ - 1) * (s - t) < s ^ (-θ) - t ^ (-θ) := by
  have hz : 0 < s / t := div_pos hs ht
  have hz1 : s / t ≠ 1 := by
    intro h
    apply hst
    exact (div_eq_one_iff_eq ht.ne').1 h
  have htan := one_sub_mul_lt_rpow_neg hθ hz hz1
  have htneg : 0 < t ^ (-θ) := Real.rpow_pos_of_pos ht (-θ)
  have hmul := mul_lt_mul_of_pos_left htan htneg
  have hRHS : t ^ (-θ) * (s / t) ^ (-θ) = s ^ (-θ) := by
    rw [Real.div_rpow hs.le ht.le, div_eq_mul_inv]
    field_simp [(Real.rpow_pos_of_pos ht (-θ)).ne']
  have hLHS : t ^ (-θ) * (1 - θ * (s / t - 1)) =
      t ^ (-θ) - θ * t ^ (-θ - 1) * (s - t) := by
    rw [Real.rpow_sub_one ht.ne' (-θ)]
    field_simp [ht.ne']
  rw [hLHS, hRHS] at hmul
  linarith


/-- The scale `d = C ^ (1 / (θ + 1))` of the critical point. -/
noncomputable def twoRoundStockRoot (θ C : ℝ) : ℝ := C ^ (θ + 1)⁻¹

/-- The unconstrained critical point `R / (1 + d)` of the stock-limited
two-round loss. -/
noncomputable def twoRoundStockCriticalPoint (θ C R : ℝ) : ℝ :=
  R / (1 + twoRoundStockRoot θ C)

theorem twoRoundStockRoot_pos {θ C : ℝ} (hC : 0 < C) :
    0 < twoRoundStockRoot θ C :=
  Real.rpow_pos_of_pos hC _

theorem twoRoundStockRoot_pow {θ C : ℝ} (hθ : 0 < θ) (hC : 0 < C) :
    twoRoundStockRoot θ C ^ (θ + 1) = C := by
  unfold twoRoundStockRoot
  simpa [one_div] using Real.rpow_inv_rpow hC.le (by linarith : θ + 1 ≠ 0)

theorem twoRoundStockCriticalPoint_pos {θ C R : ℝ} (hθ : 0 < θ) (hC : 0 < C)
    (hR : 0 < R) : 0 < twoRoundStockCriticalPoint θ C R := by
  unfold twoRoundStockCriticalPoint
  have hd := twoRoundStockRoot_pos (θ := θ) hC
  exact div_pos hR (by linarith)

theorem twoRoundStockCriticalPoint_lt {θ C R : ℝ} (hθ : 0 < θ) (hC : 0 < C)
    (hR : 0 < R) : twoRoundStockCriticalPoint θ C R < R := by
  unfold twoRoundStockCriticalPoint
  have hd := twoRoundStockRoot_pos (θ := θ) hC
  have h1 : 0 < 1 + twoRoundStockRoot θ C := by linarith
  rw [div_lt_iff₀ h1]
  nlinarith [mul_pos hR hd]

theorem twoRoundStockCriticalPoint_sub {θ C R : ℝ} (hθ : 0 < θ) (hC : 0 < C)
    (hR : 0 < R) :
    R - twoRoundStockCriticalPoint θ C R =
      twoRoundStockRoot θ C * twoRoundStockCriticalPoint θ C R := by
  unfold twoRoundStockCriticalPoint
  have hd := twoRoundStockRoot_pos (θ := θ) hC
  have h1 : 1 + twoRoundStockRoot θ C ≠ 0 := by positivity
  field_simp [h1]
  ring

theorem twoRoundStockCriticalPoint_crit {θ C R : ℝ} (hθ : 0 < θ) (hC : 0 < C)
    (hR : 0 < R) :
    C * (R - twoRoundStockCriticalPoint θ C R) ^ (-θ - 1) =
      twoRoundStockCriticalPoint θ C R ^ (-θ - 1) := by
  have hdpos := twoRoundStockRoot_pos (θ := θ) hC
  have hdC := twoRoundStockRoot_pow hθ hC
  have hxpos := twoRoundStockCriticalPoint_pos hθ hC hR
  have hxlt := twoRoundStockCriticalPoint_lt hθ hC hR
  have hsub := twoRoundStockCriticalPoint_sub hθ hC hR
  have hxR : 0 < R - twoRoundStockCriticalPoint θ C R := sub_pos.mpr hxlt
  have hpow : (R - twoRoundStockCriticalPoint θ C R) ^ (θ + 1) =
      C * twoRoundStockCriticalPoint θ C R ^ (θ + 1) := by
    rw [hsub, Real.mul_rpow hdpos.le hxpos.le, hdC]
  have hneg1 : (R - twoRoundStockCriticalPoint θ C R) ^ (-θ - 1) =
      ((R - twoRoundStockCriticalPoint θ C R) ^ (θ + 1))⁻¹ := by
    rw [show -θ - 1 = -(θ + 1) by ring, Real.rpow_neg hxR.le]
  have hneg2 : twoRoundStockCriticalPoint θ C R ^ (-θ - 1) =
      (twoRoundStockCriticalPoint θ C R ^ (θ + 1))⁻¹ := by
    rw [show -θ - 1 = -(θ + 1) by ring, Real.rpow_neg hxpos.le]
  rw [hneg1, hneg2, hpow]
  have hpowpos : 0 < twoRoundStockCriticalPoint θ C R ^ (θ + 1) :=
    Real.rpow_pos_of_pos hxpos _
  field_simp [hC.ne', hpowpos.ne']

theorem twoRoundStockCriticalPoint_value {θ C R : ℝ} (hθ : 0 < θ) (hC : 0 < C)
    (hR : 0 < R) :
    twoRoundStockCriticalPoint θ C R ^ (-θ) +
        C * (R - twoRoundStockCriticalPoint θ C R) ^ (-θ) =
      (1 + twoRoundStockRoot θ C) ^ (θ + 1) / R ^ θ := by
  have hdpos := twoRoundStockRoot_pos (θ := θ) hC
  have hdC := twoRoundStockRoot_pow hθ hC
  have hxpos := twoRoundStockCriticalPoint_pos hθ hC hR
  have hsub := twoRoundStockCriticalPoint_sub hθ hC hR
  have h1 : 0 < 1 + twoRoundStockRoot θ C := by linarith
  have hxR : 0 < R - twoRoundStockCriticalPoint θ C R := by
    rw [hsub]; positivity
  have hStep1 : C * (R - twoRoundStockCriticalPoint θ C R) ^ (-θ) =
      twoRoundStockRoot θ C * twoRoundStockCriticalPoint θ C R ^ (-θ) := by
    rw [hsub, Real.mul_rpow hdpos.le hxpos.le]
    have hmul : C * (twoRoundStockRoot θ C ^ (-θ) *
        twoRoundStockCriticalPoint θ C R ^ (-θ)) =
        (C * twoRoundStockRoot θ C ^ (-θ)) *
          twoRoundStockCriticalPoint θ C R ^ (-θ) := by ring
    rw [hmul]
    congr 1
    have hadd : twoRoundStockRoot θ C ^ (θ + 1) *
        twoRoundStockRoot θ C ^ (-θ) = twoRoundStockRoot θ C := by
      rw [← Real.rpow_add hdpos]
      have : θ + 1 + -θ = (1 : ℝ) := by ring
      rw [this, Real.rpow_one]
    rw [hdC] at hadd
    simpa [mul_comm] using hadd
  have hStep2 : twoRoundStockCriticalPoint θ C R ^ (-θ) =
      R ^ (-θ) * (1 + twoRoundStockRoot θ C) ^ θ := by
    unfold twoRoundStockCriticalPoint
    rw [Real.div_rpow hR.le h1.le, Real.rpow_neg h1.le, div_inv_eq_mul]
  calc
    twoRoundStockCriticalPoint θ C R ^ (-θ) +
        C * (R - twoRoundStockCriticalPoint θ C R) ^ (-θ) =
        (1 + twoRoundStockRoot θ C) *
          twoRoundStockCriticalPoint θ C R ^ (-θ) := by
      rw [hStep1]; ring
    _ = (1 + twoRoundStockRoot θ C) *
          (R ^ (-θ) * (1 + twoRoundStockRoot θ C) ^ θ) := by rw [hStep2]
    _ = R ^ (-θ) * ((1 + twoRoundStockRoot θ C) *
          (1 + twoRoundStockRoot θ C) ^ θ) := by ring
    _ = R ^ (-θ) * (1 + twoRoundStockRoot θ C) ^ (θ + 1) := by
      have hpowadd : (1 + twoRoundStockRoot θ C) *
          (1 + twoRoundStockRoot θ C) ^ θ =
          (1 + twoRoundStockRoot θ C) ^ (θ + 1) := by
        calc
          (1 + twoRoundStockRoot θ C) * (1 + twoRoundStockRoot θ C) ^ θ =
              (1 + twoRoundStockRoot θ C) ^ (1 : ℝ) *
                (1 + twoRoundStockRoot θ C) ^ θ := by
            rw [Real.rpow_one]
          _ = (1 + twoRoundStockRoot θ C) ^ ((1 : ℝ) + θ) := by
            rw [Real.rpow_add h1]
          _ = (1 + twoRoundStockRoot θ C) ^ (θ + 1) := by congr 1; ring
      rw [hpowadd]
    _ = (1 + twoRoundStockRoot θ C) ^ (θ + 1) / R ^ θ := by
      rw [Real.rpow_neg hR.le, div_eq_mul_inv, mul_comm]

/-- The stock-limited two-round loss is bounded below by its critical value. -/
theorem twoRoundStockLoss_rpow_lower_bound {θ C R x : ℝ}
    (hθ : 0 < θ) (hC : 0 < C) (hR : 0 < R) (hx : 0 < x) (hxR : x < R) :
    (1 + twoRoundStockRoot θ C) ^ (θ + 1) / R ^ θ ≤
      x ^ (-θ) + C * (R - x) ^ (-θ) := by
  have hxstar_pos := twoRoundStockCriticalPoint_pos hθ hC hR
  have hxstar_lt := twoRoundStockCriticalPoint_lt hθ hC hR
  have hcrit := twoRoundStockCriticalPoint_crit hθ hC hR
  have h1 := rpow_neg_sub_ge hθ hx hxstar_pos
  have hRx : 0 < R - x := sub_pos.mpr hxR
  have hRxs : 0 < R - twoRoundStockCriticalPoint θ C R := sub_pos.mpr hxstar_lt
  have h2 := rpow_neg_sub_ge hθ hRx hRxs
  have hdiff : (R - x) - (R - twoRoundStockCriticalPoint θ C R) =
      -(x - twoRoundStockCriticalPoint θ C R) := by ring
  rw [hdiff] at h2
  have h2C := mul_le_mul_of_nonneg_left h2 hC.le
  have h2C' : θ * twoRoundStockCriticalPoint θ C R ^ (-θ - 1) *
      (x - twoRoundStockCriticalPoint θ C R) ≤
      C * ((R - x) ^ (-θ) - (R - twoRoundStockCriticalPoint θ C R) ^ (-θ)) := by
    have hEq : θ * twoRoundStockCriticalPoint θ C R ^ (-θ - 1) *
        (x - twoRoundStockCriticalPoint θ C R) =
        C * (-θ * (R - twoRoundStockCriticalPoint θ C R) ^ (-θ - 1) *
          -(x - twoRoundStockCriticalPoint θ C R)) := by
      rw [← hcrit]
      ring
    rw [hEq]
    exact h2C
  have hsum : 0 ≤ (x ^ (-θ) - twoRoundStockCriticalPoint θ C R ^ (-θ)) +
      C * ((R - x) ^ (-θ) - (R - twoRoundStockCriticalPoint θ C R) ^ (-θ)) := by
    linarith
  have hval := twoRoundStockCriticalPoint_value hθ hC hR
  linarith

/-- Strict lower bound at every point different from the critical point. -/
theorem twoRoundStockLoss_rpow_lower_bound_lt {θ C R x : ℝ}
    (hθ : 0 < θ) (hC : 0 < C) (hR : 0 < R) (hx : 0 < x) (hxR : x < R)
    (hne : x ≠ twoRoundStockCriticalPoint θ C R) :
    (1 + twoRoundStockRoot θ C) ^ (θ + 1) / R ^ θ <
      x ^ (-θ) + C * (R - x) ^ (-θ) := by
  have hxstar_pos := twoRoundStockCriticalPoint_pos hθ hC hR
  have hxstar_lt := twoRoundStockCriticalPoint_lt hθ hC hR
  have hcrit := twoRoundStockCriticalPoint_crit hθ hC hR
  have h1 := rpow_neg_sub_gt hθ hx hxstar_pos hne
  have hRx : 0 < R - x := sub_pos.mpr hxR
  have hRxs : 0 < R - twoRoundStockCriticalPoint θ C R := sub_pos.mpr hxstar_lt
  have hRne : R - x ≠ R - twoRoundStockCriticalPoint θ C R := by
    intro h
    apply hne
    linarith
  have h2 := rpow_neg_sub_gt hθ hRx hRxs hRne
  have hdiff : (R - x) - (R - twoRoundStockCriticalPoint θ C R) =
      -(x - twoRoundStockCriticalPoint θ C R) := by ring
  rw [hdiff] at h2
  have h2C := mul_lt_mul_of_pos_left h2 hC
  have h2C' : θ * twoRoundStockCriticalPoint θ C R ^ (-θ - 1) *
      (x - twoRoundStockCriticalPoint θ C R) <
      C * ((R - x) ^ (-θ) - (R - twoRoundStockCriticalPoint θ C R) ^ (-θ)) := by
    have hEq : θ * twoRoundStockCriticalPoint θ C R ^ (-θ - 1) *
        (x - twoRoundStockCriticalPoint θ C R) =
        C * (-θ * (R - twoRoundStockCriticalPoint θ C R) ^ (-θ - 1) *
          -(x - twoRoundStockCriticalPoint θ C R)) := by
      rw [← hcrit]
      ring
    rw [hEq]
    exact h2C
  have hsum : 0 < (x ^ (-θ) - twoRoundStockCriticalPoint θ C R ^ (-θ)) +
      C * ((R - x) ^ (-θ) - (R - twoRoundStockCriticalPoint θ C R) ^ (-θ)) := by
    linarith
  have hval := twoRoundStockCriticalPoint_value hθ hC hR
  linarith

/-- Above the critical point, the marginal balance
`C * (R - y) ^ (-θ - 1) ≥ y ^ (-θ - 1)` holds. -/
theorem twoRoundStockCoef_nonneg {θ C R y : ℝ}
    (hθ : 0 < θ) (hC : 0 < C) (hR : 0 < R) (hy : 0 < y) (hyR : y < R)
    (hle : twoRoundStockCriticalPoint θ C R ≤ y) :
    y ^ (-θ - 1) ≤ C * (R - y) ^ (-θ - 1) := by
  have hdpos := twoRoundStockRoot_pos (θ := θ) hC
  have hdC := twoRoundStockRoot_pow hθ hC
  have h1 : 0 < 1 + twoRoundStockRoot θ C := by linarith
  have hRsub : 0 < R - y := sub_pos.mpr hyR
  have hdle : R - y ≤ twoRoundStockRoot θ C * y := by
    have h := hle
    unfold twoRoundStockCriticalPoint at h
    have hmul := mul_le_mul_of_nonneg_right h h1.le
    rw [div_mul_cancel₀ _ h1.ne'] at hmul
    nlinarith
  have hratio : (R - y) / y ≤ twoRoundStockRoot θ C := by
    rw [div_le_iff₀ hy]
    exact hdle
  have hratio_pow : ((R - y) / y) ^ (θ + 1) ≤ twoRoundStockRoot θ C ^ (θ + 1) :=
    Real.rpow_le_rpow (div_nonneg hRsub.le hy.le) hratio (by linarith)
  rw [Real.div_rpow hRsub.le hy.le, hdC] at hratio_pow
  have hyPowPos : 0 < y ^ (θ + 1) := Real.rpow_pos_of_pos hy _
  have hAleB : (R - y) ^ (θ + 1) ≤ C * y ^ (θ + 1) :=
    (div_le_iff₀ hyPowPos).mp hratio_pow
  have hApos : 0 < (R - y) ^ (θ + 1) := Real.rpow_pos_of_pos hRsub _
  have hBpos : 0 < C * y ^ (θ + 1) := mul_pos hC hyPowPos
  have hinv : (C * y ^ (θ + 1))⁻¹ ≤ ((R - y) ^ (θ + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hApos hAleB
  have hmul := mul_le_mul_of_nonneg_left hinv hC.le
  have hleft : C * (C * y ^ (θ + 1))⁻¹ = (y ^ (θ + 1))⁻¹ := by
    rw [mul_inv_rev]
    field_simp [hC.ne', hyPowPos.ne']
  rw [hleft] at hmul
  have hRyneg : (R - y) ^ (-θ - 1) = ((R - y) ^ (θ + 1))⁻¹ := by
    rw [show -θ - 1 = -(θ + 1) by ring, Real.rpow_neg hRsub.le]
  have hyneg : y ^ (-θ - 1) = (y ^ (θ + 1))⁻¹ := by
    rw [show -θ - 1 = -(θ + 1) by ring, Real.rpow_neg hy.le]
  rw [hRyneg, hyneg]
  exact hmul

/-- Strict monotonicity of the stock-limited loss on `[R / (1 + d), R)`. -/
theorem twoRoundStockLoss_rpow_monotoneOn {θ C R x y : ℝ}
    (hθ : 0 < θ) (hC : 0 < C) (hR : 0 < R)
    (hy : 0 < y) (hyR : y < R) (hxR : x < R)
    (hle : twoRoundStockCriticalPoint θ C R ≤ y) (hyx : y ≤ x) :
    y ^ (-θ) + C * (R - y) ^ (-θ) ≤ x ^ (-θ) + C * (R - x) ^ (-θ) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact le_rfl
  · have hx : 0 < x := hy.trans hlt
    have hRx : 0 < R - x := sub_pos.mpr hxR
    have hRy : 0 < R - y := sub_pos.mpr hyR
    have h1 := rpow_neg_sub_gt hθ hx hy hlt.ne'
    have hRne : R - x ≠ R - y := by
      intro h
      apply hlt.ne
      linarith
    have h2 := rpow_neg_sub_gt hθ hRx hRy hRne
    have hdiff : (R - x) - (R - y) = -(x - y) := by ring
    rw [hdiff] at h2
    have h2C := mul_lt_mul_of_pos_left h2 hC
    have h2C' : θ * C * (R - y) ^ (-θ - 1) * (x - y) <
        C * ((R - x) ^ (-θ) - (R - y) ^ (-θ)) := by
      have hEq : θ * C * (R - y) ^ (-θ - 1) * (x - y) =
          C * (-θ * (R - y) ^ (-θ - 1) * -(x - y)) := by ring
      rw [hEq]
      exact h2C
    have hcoef := twoRoundStockCoef_nonneg hθ hC hR hy hyR hle
    have hcoef' : 0 ≤ (C * (R - y) ^ (-θ - 1) - y ^ (-θ - 1)) * (x - y) :=
      mul_nonneg (sub_nonneg.mpr hcoef) (sub_nonneg.mpr hlt.le)
    have hsum : 0 < (x ^ (-θ) - y ^ (-θ)) +
        C * ((R - x) ^ (-θ) - (R - y) ^ (-θ)) := by
      have h1' : -θ * y ^ (-θ - 1) * (x - y) < x ^ (-θ) - y ^ (-θ) := h1
      nlinarith [mul_nonneg hθ.le hcoef', h1', h2C']
    linarith
