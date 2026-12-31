import Trial.Power.Axioms.TwoRatesFixedStateValueConvexity
import Trial.Power.Axioms.TwoRatesFixedStateRegimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Fixed-state value at the feasibility boundary

The general fixed-state value vanishes exactly outside the feasible set on a
positive horizon.  For two rounds, the explicit regime formulas give strict
comparative statics on each regime and divergence at the stock feasibility
boundary.
-/

namespace SafeAgents.TwoRates

open Filter Set Topology

/-- On a positive horizon, the fixed-state value is zero exactly when no
feasible plan exists.  In particular, its default value at an infeasible state
does not hide a feasible zero-loss problem. -/
theorem roundFixedStateValue_eq_zero_iff_not_feasible
    {K : ℕ} {a R x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hK : 0 < K) :
    roundFixedStateValue K a R x g θ = 0 ↔
      ¬ ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V := by
  constructor
  · intro hzero hfeas
    obtain ⟨U, hU⟩ := hfeas
    obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
    have hpos := roundFixedStateValue_pos hg hK hV
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · intro hno
    have hleast : ¬ ∃ V : ℕ → ℝ, RoundLeastLossFrom K a R x g θ V := by
      rintro ⟨V, hV⟩
      exact hno ⟨V, hV.1⟩
    rw [roundFixedStateValue, dite_eq_right hleast]

/-- For `a < 1` and at least two rounds, the zero set is exactly the complement
of the sharp feasible interval `0 < x < R`. -/
theorem roundFixedStateValue_eq_zero_iff_of_lt_one
    {K : ℕ} {a R x g θ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hK : 2 ≤ K) :
    roundFixedStateValue K a R x g θ = 0 ↔ ¬ (0 < x ∧ x < R) := by
  rw [roundFixedStateValue_eq_zero_iff_not_feasible ha hg hg1 hθ (by omega),
    exists_roundPlanFrom_ge_two_iff_of_lt_one ha1 hK]

/-- Value formula for the two-round step-limited regime. -/
theorem roundFixedStateValue_two_eq_of_le {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (h : x ≤ a * R) :
    roundFixedStateValue 2 a R x g θ = (1 + g * a ^ θ) * x ^ (-θ) := by
  have haR : 0 < a * R := hx.trans_le h
  have hR : 0 < R := by
    by_contra hnot
    have hRle : R ≤ 0 := le_of_not_gt hnot
    have : a * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hRle
    linarith
  have hxR : x < R := by
    apply h.trans_lt
    simpa using mul_lt_mul_of_pos_right ha1 hR
  let V := roundTwoLevelPlan 2 x (roundFixedTwoNext a R x)
  have hV : RoundLeastLossFrom 2 a R x g θ V :=
    roundLeastLossFrom_two ha ha1 hg hθ hx hxR
  rw [roundFixedStateValue_eq hV]
  exact roundLoss_roundFixedTwo_of_le ha ha1 hx h

/-- Value formula for the two-round stock-limited regime. -/
theorem roundFixedStateValue_two_eq_of_ge {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hxR : x < R) (h : a * R ≤ x) :
    roundFixedStateValue 2 a R x g θ =
      x ^ (-θ) + g * ((R - x) / (1 - a)) ^ (-θ) := by
  let V := roundTwoLevelPlan 2 x (roundFixedTwoNext a R x)
  have hV : RoundLeastLossFrom 2 a R x g θ V :=
    roundLeastLossFrom_two ha ha1 hg hθ hx hxR
  rw [roundFixedStateValue_eq hV]
  exact roundLoss_roundFixedTwo_of_ge ha ha1 h

/-- In the step-limited regime the two-round value is strictly decreasing in
the initial count. -/
theorem roundFixedStateValue_two_lt_of_lt_of_le {a R x y g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hy : 0 < y) (hxy : x < y) (hyR : y ≤ a * R) :
    roundFixedStateValue 2 a R y g θ < roundFixedStateValue 2 a R x g θ := by
  rw [roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hy hyR,
    roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hx (hxy.le.trans hyR)]
  have hpow : y ^ (-θ) < x ^ (-θ) :=
    (Real.rpow_lt_rpow_iff_of_neg hy hx (neg_lt_zero.mpr hθ)).2 hxy
  have hcoeff : 0 < 1 + g * a ^ θ := by
    have : 0 < a ^ θ := Real.rpow_pos_of_pos ha θ
    positivity
  exact mul_lt_mul_of_pos_left hpow hcoeff

/-- Increasing the stock strictly lowers the two-round value throughout the
stock-limited regime. -/
theorem roundFixedStateValue_two_lt_of_stock_lt_of_ge {a R S x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hxR : x < R) (hRS : R < S) (hxS : a * S ≤ x) :
    roundFixedStateValue 2 a S x g θ < roundFixedStateValue 2 a R x g θ := by
  have hxS' : x < S := hxR.trans hRS
  have hxRreg : a * R ≤ x :=
    (mul_le_mul_of_nonneg_left hRS.le ha.le).trans hxS
  rw [roundFixedStateValue_two_eq_of_ge ha ha1 hg hθ hx hxS' hxS,
    roundFixedStateValue_two_eq_of_ge ha ha1 hg hθ hx hxR hxRreg]
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hbaseR : 0 < (R - x) / (1 - a) := div_pos (sub_pos.mpr hxR) hb
  have hbaseS : 0 < (S - x) / (1 - a) := div_pos (sub_pos.mpr hxS') hb
  have hbases : (R - x) / (1 - a) < (S - x) / (1 - a) := by
    apply (div_lt_div_iff_of_pos_right hb).2
    linarith
  have hpow : ((S - x) / (1 - a)) ^ (-θ) < ((R - x) / (1 - a)) ^ (-θ) :=
    (Real.rpow_lt_rpow_iff_of_neg hbaseS hbaseR (neg_lt_zero.mpr hθ)).2 hbases
  have hmul := mul_lt_mul_of_pos_left hpow hg
  linarith

/-- The step-limited two-round value is independent of the stock bound: this
is the plateau that prevents a global strict strengthening of stock
monotonicity. -/
theorem roundFixedStateValue_two_eq_of_stock_le_of_le {a R S x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hRS : R ≤ S) (hxR : x ≤ a * R) :
    roundFixedStateValue 2 a R x g θ = roundFixedStateValue 2 a S x g θ := by
  have hxS : x ≤ a * S := hxR.trans (mul_le_mul_of_nonneg_left hRS ha.le)
  rw [roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hx hxR,
    roundFixedStateValue_two_eq_of_le ha ha1 hg hθ hx hxS]

/-- At the two-round feasibility boundary, the fixed-state value diverges to
`+∞` as the initial count approaches `R` from below. -/
theorem tendsto_roundFixedStateValue_two_nhdsLT {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun x => roundFixedStateValue 2 a R x g θ) (𝓝[<] R) atTop := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] R) (𝓝 R) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio R))
  have hsub : Tendsto (fun x : ℝ => R - x) (𝓝[<] R) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := R) (f := 𝓝[<] R)).sub hid
    simpa using h
  have hdiv : Tendsto (fun x : ℝ => (R - x) / (1 - a)) (𝓝[<] R) (𝓝 0) := by
    simpa using hsub.div_const (1 - a)
  have hbasepos : ∀ᶠ x in 𝓝[<] R, (R - x) / (1 - a) ∈ Ioi 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_pos (sub_pos.mpr hx) hb
  have hbase : Tendsto (fun x : ℝ => (R - x) / (1 - a)) (𝓝[<] R) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdiv, hbasepos⟩
  have hpow : Tendsto (fun x : ℝ => ((R - x) / (1 - a)) ^ (-θ))
      (𝓝[<] R) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (y := -θ) (neg_lt_zero.mpr hθ)).comp hbase
  have hcross : a * R < R := by
    simpa using mul_lt_mul_of_pos_right ha1 hR
  have hreg : ∀ᶠ x in 𝓝[<] R, a * R ≤ x := by
    have hmem : ∀ᶠ x in 𝓝 R, a * R < x := Ioi_mem_nhds hcross
    have hmem' := hmem.filter_mono (nhdsWithin_le_nhds (s := Iio R))
    filter_upwards [hmem'] with x hx
    exact hx.le
  have hxpos : ∀ᶠ x in 𝓝[<] R, 0 < x := by
    have hmem : ∀ᶠ x in 𝓝 R, 0 < x := Ioi_mem_nhds hR
    exact hmem.filter_mono (nhdsWithin_le_nhds (s := Iio R))
  have hlower : (fun x : ℝ => g * ((R - x) / (1 - a)) ^ (-θ)) ≤ᶠ[𝓝[<] R]
      (fun x => roundFixedStateValue 2 a R x g θ) := by
    filter_upwards [hreg, hxpos, self_mem_nhdsWithin] with x hxreg hxpos hxR
    rw [roundFixedStateValue_two_eq_of_ge ha ha1 hg hθ hxpos hxR hxreg]
    have hpowpos : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hxpos _
    linarith
  exact tendsto_atTop_mono' _ hlower (hpow.const_mul_atTop hg)

end SafeAgents.TwoRates
