import Trial.Power.OwnReference.StockOwnFoldThresholdSecondOrder
import Trial.Power.OwnReference.StockOwnFoldThresholdEndpointRates

/-!
# Second-order fold-threshold expansions at the large-`γr` boundary

The merged large-`γr` rate file proves `O(1/γr)` convergence of both
own-reference fold thresholds to their `γr → ∞` limits.  This file upgrades
that to a second-order expansion: after subtracting the explicit first-order
term in `1/γr`, the threshold error is `O(1/γr²)` with an explicit constant.

The two ingredients are:

* the exact expansion
  `foldLossRatio S c r = c + (S-c)/r + O(1/r²)`, and
* the quadratic Möbius remainder bounds in
  `StockOwnFoldThresholdSecondOrder.lean`.

The upper threshold uses a two-sided variant of the Möbius remainder bound on
the interval `q ≤ (1+c)/2 < 1`, supplied below.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.FoldCharacterisation
open SafeAgents.StockChain.OwnFixedPoint.FoldNormalForm
open SafeAgents.StockChain.OwnFixedPoint.GammaRSlice
open SafeAgents.StockChain.OwnFixedPoint.FoldThresholdBoundaries
open SafeAgents.StockChain.OwnFixedPoint.ZetaInfinity

variable {S c r q q₀ q₁ L : ℝ}

/-! ## The pure-loss ratio at large `γr` -/

/-- Exact second-order expansion of the two-power ratio in `1/r`. -/
lemma foldLossRatio_gammaR_secondOrder (S c r : ℝ) (hr : r ≠ 0)
    (hD : S + r + r ^ 2 ≠ 0) :
    foldLossRatio S c r =
      c + (S - c) / r +
        (c * (1 - S) * r - S * (S - c)) / (r * (S + r + r ^ 2)) := by
  unfold foldLossRatio
  field_simp [hr, hD]
  ring

/-- Explicit quadratic remainder for the large-`γr` ratio expansion. -/
lemma abs_foldLossRatio_gammaR_secondOrder_remainder_le
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hr : 1 ≤ r) :
    |foldLossRatio S c r - c - (S - c) / r| ≤
      (c * (1 - S) + S * |S - c|) / r ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hD : 0 < S + r + r ^ 2 := foldLossRatio_denom_pos hS0 hr0
  have hrewrite : foldLossRatio S c r - c - (S - c) / r =
      (c * (1 - S) * r - S * (S - c)) / (r * (S + r + r ^ 2)) := by
    rw [foldLossRatio_gammaR_secondOrder S c r hr0.ne' hD.ne']
    ring
  rw [hrewrite, abs_div, abs_of_pos (by positivity : 0 < r * (S + r + r ^ 2))]
  have hnum : |c * (1 - S) * r - S * (S - c)| ≤
      c * (1 - S) * r + S * |S - c| := by
    calc
      |c * (1 - S) * r - S * (S - c)| ≤
          |c * (1 - S) * r| + |S * (S - c)| := abs_sub _ _
      _ = c * (1 - S) * r + S * |S - c| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0,
          abs_of_nonneg (by linarith : 0 ≤ 1 - S), abs_of_pos hr0,
          abs_of_nonneg hS0]
  have hprod : r ^ 3 ≤ r * (S + r + r ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r] :
      r ^ 2 ≤ S + r + r ^ 2) hr0.le
    nlinarith
  have hnum_nonneg : 0 ≤ c * (1 - S) * r + S * |S - c| := by
    have h1 : 0 ≤ c * (1 - S) := mul_nonneg hc0 (by linarith)
    have h2 : 0 ≤ S * |S - c| := mul_nonneg hS0 (abs_nonneg _)
    nlinarith
  calc
    |c * (1 - S) * r - S * (S - c)| / (r * (S + r + r ^ 2)) ≤
        (c * (1 - S) * r + S * |S - c|) / (r * (S + r + r ^ 2)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (c * (1 - S) * r + S * |S - c|) / r ^ 3 :=
      div_le_div_of_nonneg_left hnum_nonneg (by positivity) hprod
    _ = c * (1 - S) / r ^ 2 + S * |S - c| / r ^ 3 := by
      field_simp [hr0.ne']
    _ ≤ c * (1 - S) / r ^ 2 + S * |S - c| / r ^ 2 := by
      have hpow : r ^ 2 ≤ r ^ 3 := by
        have h := mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ r - 1)
        nlinarith
      have hterm : S * |S - c| / r ^ 3 ≤ S * |S - c| / r ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hS0 (abs_nonneg _))
          (sq_pos_of_pos hr0) hpow
      linarith
    _ = (c * (1 - S) + S * |S - c|) / r ^ 2 := by ring

/-! ## A two-sided upper-Möbius quadratic remainder bound -/

/-- On a two-sided ratio interval `0 ≤ q ≤ q₁ < 1`, the quadratic remainder
in the upper Möbius expansion has an explicit bound. -/
lemma abs_foldUpperMobius_secondOrder_remainder_le_of_le
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hqq₁ : q ≤ q₁)
    (hq₀1 : q₀ < 1) (hq₁1 : q₁ < 1) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
        (|L| * (2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 2 * (1 - Real.sqrt q₀) ^ 2)) * (q - q₀) ^ 2 := by
  have hq₁0 : 0 ≤ q₁ := hq.trans hqq₁
  have hq1 : q < 1 := lt_of_le_of_lt hqq₁ hq₁1
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have ht : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr hq₀
  have hs1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq hq1
    simpa using h
  have ht1 : Real.sqrt q₀ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀.le hq₀1
    simpa using h
  have hq₁1' : Real.sqrt q₁ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₁0 hq₁1
    simpa using h
  have hs_le : Real.sqrt q ≤ Real.sqrt q₁ := Real.sqrt_le_sqrt hqq₁
  have hsum : 0 < Real.sqrt q + Real.sqrt q₀ :=
    add_pos_of_nonneg_of_pos hs ht
  have hD : 0 < (1 - Real.sqrt q₀) ^ 2 *
      (Real.sqrt q + Real.sqrt q₀) ^ 2 := by positivity
  rw [show foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2) =
      L * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
        (2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀) by
    rw [foldUpperMobius_sub_eq_linear_add_quadratic hq hq1 hq₀ hq₀1]
    ring]
  have hRabs : |L * (q - q₀) ^ 2 /
      ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) *
        (2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀)| =
      (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| := by
    simp only [abs_mul, abs_div, abs_of_pos hD,
      abs_of_nonneg (sq_nonneg (q - q₀))]
  rw [hRabs]
  have hsum_sq : Real.sqrt q₀ ^ 2 ≤
      (Real.sqrt q + Real.sqrt q₀) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt q), mul_nonneg hs ht.le]
  have hD₀ : 0 < (1 - Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2 := by
    positivity
  have hDle : (1 - Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2 ≤
      (1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  have htwo : 2 / (1 - Real.sqrt q) ≤ 2 / (1 - Real.sqrt q₁) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hq₁1') (by linarith)
  have hbracket_abs : |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
      2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀ := by
    calc
      |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
          |2 / (1 - Real.sqrt q)| + |1 / Real.sqrt q₀| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (2 / (1 - Real.sqrt q)) (-(1 / Real.sqrt q₀))
      _ = 2 / (1 - Real.sqrt q) + 1 / Real.sqrt q₀ := by
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      _ ≤ 2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀ := by linarith
  have hdiv : |L| * (q - q₀) ^ 2 /
      ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2) ≤
      |L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hD₀ hDle
  calc
    (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * (Real.sqrt q + Real.sqrt q₀) ^ 2)) *
        |2 / (1 - Real.sqrt q) - 1 / Real.sqrt q₀| ≤
      (|L| * (q - q₀) ^ 2 /
        ((1 - Real.sqrt q₀) ^ 2 * Real.sqrt q₀ ^ 2)) *
        (2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀) :=
      mul_le_mul hdiv hbracket_abs (abs_nonneg _) (by positivity)
    _ = (|L| * (2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 2 * (1 - Real.sqrt q₀) ^ 2)) * (q - q₀) ^ 2 := by
      field_simp [ht.ne', show 1 - Real.sqrt q₀ ≠ 0 by linarith]

/-- The two-sided upper-Möbius remainder bound with an error budget `E` for
`|q - q₀|`. -/
lemma abs_foldUpperMobius_secondOrder_remainder_le_of_le_of_error
    (hq : 0 ≤ q) (hq₀ : 0 < q₀) (hqq₁ : q ≤ q₁)
    (hq₀1 : q₀ < 1) (hq₁1 : q₁ < 1) {E : ℝ} (hδ : |q - q₀| ≤ E) :
    |foldUpperMobius L q - foldUpperMobius L q₀ -
      L * (q - q₀) / (Real.sqrt q₀ * (1 - Real.sqrt q₀) ^ 2)| ≤
        (|L| * (2 / (1 - Real.sqrt q₁) + 1 / Real.sqrt q₀) /
          (Real.sqrt q₀ ^ 2 * (1 - Real.sqrt q₀) ^ 2)) * E ^ 2 := by
  apply (abs_foldUpperMobius_secondOrder_remainder_le_of_le
    (L := L) hq hq₀ hqq₁ hq₀1 hq₁1).trans
  have hq₁0 : 0 ≤ q₁ := hq.trans hqq₁
  have hq₁1' : Real.sqrt q₁ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₁0 hq₁1
    simpa using h
  have hq₀1' : Real.sqrt q₀ < 1 := by
    have h := Real.sqrt_lt_sqrt hq₀.le hq₀1
    simpa using h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs (q - q₀)]
  simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg (q - q₀)) hδ

end SafeAgents.StockChain.OwnFixedPoint.FoldThresholdRates
