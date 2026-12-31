import Trial.Power.Axioms.TwoRatesSharpTruncation

/-!
# Uniform stock-scale truncation bounds for the two-rates optimum

The finite and infinite canonical optimal losses have the same stock
homogeneity.  Consequently the geometric truncation constant can be evaluated
at a lower stock bound and used for every larger stock, and the relative
truncation error is independent of the stock scale.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- The canonical finite-horizon optimal loss has exact stock homogeneity. -/
theorem roundOptimalLoss_scale {K : ℕ} {a g θ R c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hc : 0 < c) (hK : 1 ≤ K) :
    roundOptimalLoss K a g θ (c * R) =
      c ^ (-θ) * roundOptimalLoss K a g θ R := by
  have hplan := (roundOptimalPlan_leastLoss (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK).1
  change roundLoss g θ K (roundOptimalPlan K a g θ (c * R)) =
    c ^ (-θ) * roundLoss g θ K (roundOptimalPlan K a g θ R)
  rw [roundOptimalPlan_roundScale]
  exact roundLoss_roundScale hc hplan.2.1

/-- The fixed-ban truncation constant has exact stock homogeneity. -/
theorem roundBanTruncationConst_scale (a g θ R c : ℝ) (s : ℕ)
    (hR : 0 ≤ R) (hc : 0 ≤ c) :
    roundBanTruncationConst a g θ (c * R) s =
      c ^ (-θ) * roundBanTruncationConst a g θ R s := by
  unfold roundBanTruncationConst
  rw [Real.mul_rpow hc hR]
  ring

/-- The all-horizon truncation constant has exact stock homogeneity. -/
theorem roundOptimalLossUniformTruncationConst_scale {a g θ R c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hc : 0 < c) :
    roundOptimalLossUniformTruncationConst a g θ (c * R) =
      c ^ (-θ) * roundOptimalLossUniformTruncationConst a g θ R := by
  let s := roundFirstBanCrossing a g θ
  change roundBanTruncationConst a g θ (c * R) s / roundK g θ ^ (s + 1) +
      roundOptimalLossInf a g θ (c * R) / roundK g θ ^ s =
    c ^ (-θ) * (roundBanTruncationConst a g θ R s / roundK g θ ^ (s + 1) +
      roundOptimalLossInf a g θ R / roundK g θ ^ s)
  rw [roundBanTruncationConst_scale a g θ R c s hR.le hc.le,
    roundOptimalLossInf_scale ha0 ha1 hg0 hg1 hθ hR hc]
  ring

/-- The all-horizon truncation constant is antitone in the stock bound. -/
theorem roundOptimalLossUniformTruncationConst_le_of_stock_le {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hRS : R ≤ S) :
    roundOptimalLossUniformTruncationConst a g θ S ≤
      roundOptimalLossUniformTruncationConst a g θ R := by
  let c := S / R
  have hS : 0 < S := hR.trans_le hRS
  have hc : 0 < c := div_pos hS hR
  have hc1 : 1 ≤ c := (one_le_div hR).2 hRS
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  rw [← hSR, roundOptimalLossUniformTruncationConst_scale
    ha0 ha1 hg0 hg1 hθ hR hc]
  have hfactor : c ^ (-θ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
  have hpos : 0 < roundOptimalLossUniformTruncationConst a g θ R :=
    roundOptimalLossUniformTruncationConst_pos ha0 ha1 hg0 hg1 hθ hR
  nlinarith

/-- **A single geometric bound uniform over all larger stock bounds.**  The
constant is evaluated at `R`, not at the actual stock `S`. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric_of_stock_le
    {K : ℕ} {a g θ R S : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hRS : R ≤ S) (hK : 1 ≤ K) :
    roundOptimalLossInf a g θ S - roundOptimalLoss K a g θ S ≤
      roundOptimalLossUniformTruncationConst a g θ R * roundK g θ ^ K := by
  have hS : 0 < S := hR.trans_le hRS
  have hbound := roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric
    (K := K) (a := a) (g := g) (θ := θ) (R := S)
    ha0 ha1 hg0 hg1 hθ hS hK
  have hconst := roundOptimalLossUniformTruncationConst_le_of_stock_le
    ha0 ha1 hg0 hg1 hθ hR hRS
  exact hbound.trans (mul_le_mul_of_nonneg_right hconst
    (pow_nonneg (roundK_pos hg0).le K))

/-- The uniform stock-scale bound also controls the absolute value error. -/
theorem dist_roundOptimalLoss_le_uniform_geometric_of_stock_le
    {K : ℕ} {a g θ R S : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hRS : R ≤ S) (hK : 1 ≤ K) :
    dist (roundOptimalLoss K a g θ S) (roundOptimalLossInf a g θ S) ≤
      roundOptimalLossUniformTruncationConst a g θ R * roundK g θ ^ K := by
  have hS : 0 < S := hR.trans_le hRS
  have hfin : roundOptimalLoss K a g θ S ≤ roundOptimalLossInf a g θ S :=
    roundOptimalLoss_le_roundOptimalLossInf ha0 ha1 hg0 hg1 hθ hS (by omega)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfin)]
  simpa only [neg_sub] using
    (roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric_of_stock_le
      (K := K) ha0 ha1 hg0 hg1 hθ hR hRS hK)

/-- The absolute truncation error scales by exactly the same negative power as
the optimal loss itself. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_scale {K : ℕ} {a g θ R c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hc : 0 < c) (hK : 1 ≤ K) :
    roundOptimalLossInf a g θ (c * R) - roundOptimalLoss K a g θ (c * R) =
      c ^ (-θ) * (roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R) := by
  rw [roundOptimalLossInf_scale ha0 ha1 hg0 hg1 hθ hR hc,
    roundOptimalLoss_scale ha0 ha1 hg0 hg1 hθ hR hc hK]
  ring

/-- **The relative truncation error is independent of the stock scale.** -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_div_scale {K : ℕ} {a g θ R c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hc : 0 < c) (hK : 1 ≤ K) :
    (roundOptimalLossInf a g θ (c * R) - roundOptimalLoss K a g θ (c * R)) /
        roundOptimalLossInf a g θ (c * R) =
      (roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R) /
        roundOptimalLossInf a g θ R := by
  rw [roundOptimalLossInf_sub_roundOptimalLoss_scale
    ha0 ha1 hg0 hg1 hθ hR hc hK,
    roundOptimalLossInf_scale ha0 ha1 hg0 hg1 hθ hR hc]
  have hfactor : c ^ (-θ) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hInf := (roundOptimalLossInf_pos ha0 ha1 hg0 hg1 hθ hR).ne'
  field_simp [hfactor, hInf]

/-- Any two positive stock levels have exactly the same relative truncation
error. -/
theorem roundOptimalLoss_relativeTruncation_eq_of_pos {K : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hK : 1 ≤ K) :
    (roundOptimalLossInf a g θ S - roundOptimalLoss K a g θ S) /
        roundOptimalLossInf a g θ S =
      (roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R) /
        roundOptimalLossInf a g θ R := by
  let c := S / R
  have hc : 0 < c := div_pos hS hR
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  have h := roundOptimalLossInf_sub_roundOptimalLoss_div_scale
    (K := K) (a := a) (g := g) (θ := θ) (R := R) (c := c)
    ha0 ha1 hg0 hg1 hθ hR hc hK
  rwa [hSR] at h

/-- **A relative geometric bound uniform over every positive stock level.**
The right side uses only the reference stock `R`; the left side may be
evaluated at any other positive stock `S`. -/
theorem roundOptimalLoss_relativeTruncation_le_uniform_geometric
    {K : ℕ} {a g θ R S : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hR : 0 < R) (hS : 0 < S) (hK : 1 ≤ K) :
    (roundOptimalLossInf a g θ S - roundOptimalLoss K a g θ S) /
        roundOptimalLossInf a g θ S ≤
      (roundOptimalLossUniformTruncationConst a g θ R /
        roundOptimalLossInf a g θ R) * roundK g θ ^ K := by
  rw [roundOptimalLoss_relativeTruncation_eq_of_pos
    ha0 ha1 hg0 hg1 hθ hR hS hK]
  have hbound := roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  have hInf := roundOptimalLossInf_pos ha0 ha1 hg0 hg1 hθ hR
  apply (div_le_iff₀ hInf).2
  calc
    roundOptimalLossInf a g θ R - roundOptimalLoss K a g θ R ≤
        roundOptimalLossUniformTruncationConst a g θ R * roundK g θ ^ K := hbound
    _ = (roundOptimalLossUniformTruncationConst a g θ R /
        roundOptimalLossInf a g θ R * roundK g θ ^ K) *
          roundOptimalLossInf a g θ R := by
      field_simp [hInf.ne']

end SafeAgents.TwoRates
