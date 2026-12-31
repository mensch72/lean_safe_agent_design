import Trial.Power.Axioms.TwoRatesOptimalHorizon
import Trial.Power.Axioms.TwoRatesOptimalStatics
import Trial.Power.Axioms.TwoRatesAStatics

/-!
# The canonical infinite-horizon optimum and its comparative statics

The merged horizon results use the shifted horizons `N + s₀ + 1`.  Here we name
the canonical finite and infinite optimal plans and values, remove that shift
from the convergence statements, and transfer the finite-horizon order
properties to the explicit infinite-horizon loss.
-/

namespace SafeAgents.TwoRates

open Filter
open scoped Topology

/-- The canonical least-loss plan on a finite horizon. -/
noncomputable def roundOptimalPlan (K : ℕ) (a g θ R : ℝ) : ℕ → ℝ :=
  roundBanCandV K a g θ R (roundOptimalBan K a g θ)

/-- The canonical finite-horizon optimal loss. -/
noncomputable def roundOptimalLoss (K : ℕ) (a g θ R : ℝ) : ℝ :=
  roundLoss g θ K (roundOptimalPlan K a g θ R)

/-- The canonical finite-horizon optimal long-term power. -/
noncomputable def roundOptimalL (K : ℕ) (a g θ R : ℝ) : ℝ :=
  roundL g θ K (roundOptimalPlan K a g θ R)

/-- The pointwise limit of the canonical optimal plans. -/
noncomputable def roundOptimalPlanInf (a g θ R : ℝ) : ℕ → ℝ :=
  roundBanCandVInf a g θ R (roundFirstBanCrossing a g θ)

/-- The explicit infinite-horizon optimal loss. -/
noncomputable def roundOptimalLossInf (a g θ R : ℝ) : ℝ :=
  roundBanCandVLossInf a g θ R (roundFirstBanCrossing a g θ)

/-- The explicit infinite-horizon optimal long-term power. -/
noncomputable def roundOptimalLInf (a g θ R : ℝ) : ℝ :=
  -Real.logb 2 (roundOptimalLossInf a g θ R)

/-- The named canonical finite plan is least-loss. -/
theorem roundOptimalPlan_leastLoss {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    RoundPlan K a R (roundOptimalPlan K a g θ R) ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W →
        roundOptimalLoss K a g θ R ≤ roundLoss g θ K W := by
  simpa only [roundOptimalPlan, roundOptimalLoss] using
    (roundBanCandV_optimalBan_leastLoss (K := K) (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR hK)

/-- The infinite-horizon optimal loss is positive. -/
theorem roundOptimalLossInf_pos {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) : 0 < roundOptimalLossInf a g θ R := by
  exact roundBanCandVLossInf_pos ha0 ha1 hg0 hg1 hθ hR
    (roundFirstBanCrossing a g θ)

/-- The canonical optimal loss converges along the ordinary, unshifted
horizon sequence. -/
theorem tendsto_roundOptimalLoss {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun K : ℕ => roundOptimalLoss K a g θ R) atTop
      (nhds (roundOptimalLossInf a g θ R)) := by
  refine (tendsto_add_atTop_iff_nat
    (f := fun K : ℕ => roundOptimalLoss K a g θ R)
    (roundFirstBanCrossing a g θ + 1)).mp ?_
  simpa only [roundOptimalLoss, roundOptimalPlan, roundOptimalLossInf,
    Nat.add_assoc] using
    (tendsto_roundLoss_optimalBan_add_firstBanCrossing
      (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR)

/-- The canonical optimal long-term power converges along the ordinary,
unshifted horizon sequence. -/
theorem tendsto_roundOptimalL {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    Tendsto (fun K : ℕ => roundOptimalL K a g θ R) atTop
      (nhds (roundOptimalLInf a g θ R)) := by
  refine (tendsto_add_atTop_iff_nat
    (f := fun K : ℕ => roundOptimalL K a g θ R)
    (roundFirstBanCrossing a g θ + 1)).mp ?_
  simpa only [roundOptimalL, roundOptimalPlan, roundOptimalLInf,
    roundOptimalLossInf, Nat.add_assoc] using
    (tendsto_roundL_optimalBan_add_firstBanCrossing
      (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR)

/-- Every fixed date of the canonical optimal plan converges along the
ordinary, unshifted horizon sequence. -/
theorem tendsto_roundOptimalPlan_date {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (t : ℕ) :
    Tendsto (fun K : ℕ => roundOptimalPlan K a g θ R t) atTop
      (nhds (roundOptimalPlanInf a g θ R t)) := by
  refine (tendsto_add_atTop_iff_nat
    (f := fun K : ℕ => roundOptimalPlan K a g θ R t)
    (roundFirstBanCrossing a g θ + 1)).mp ?_
  simpa only [roundOptimalPlan, roundOptimalPlanInf, Nat.add_assoc] using
    (tendsto_roundBanCandV_optimalBan_add_firstBanCrossing_date
      (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ t)

/-- Every sequence of least-loss plans on all positive horizons converges
pointwise to the same explicit infinite-horizon plan. -/
theorem tendsto_leastLoss_roundPlan_date {a g θ R : ℝ}
    {W : ℕ → ℕ → ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R)
    (hW : ∀ K : ℕ, 1 ≤ K → RoundPlan K a R (W K))
    (hWleast : ∀ (K : ℕ), 1 ≤ K → ∀ U : ℕ → ℝ,
      RoundPlan K a R U → roundLoss g θ K (W K) ≤ roundLoss g θ K U)
    (t : ℕ) :
    Tendsto (fun K : ℕ => W K t) atTop
      (nhds (roundOptimalPlanInf a g θ R t)) := by
  refine (tendsto_add_atTop_iff_nat (f := fun K : ℕ => W K t)
    (roundFirstBanCrossing a g θ + 1)).mp ?_
  simpa only [roundOptimalPlanInf, Nat.add_assoc] using
    (tendsto_leastLoss_roundPlan_add_firstBanCrossing_date
      (W := fun N => W (N + roundFirstBanCrossing a g θ + 1))
      ha0 ha1 hg0 hg1 hθ hR
      (fun N => hW _ (by omega))
      (fun N U hU => hWleast _ (by omega) U hU) t)

/-- The finite canonical optimal loss strictly increases with the horizon. -/
theorem roundOptimalLoss_lt_of_horizon_lt {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) (hKL : K < L) :
    roundOptimalLoss K a g θ R < roundOptimalLoss L a g θ R := by
  have hV := roundOptimalPlan_leastLoss (K := K) ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hW := roundOptimalPlan_leastLoss (K := L) ha0 ha1 hg0 hg1 hθ hR (by omega)
  exact roundLeastLoss_loss_lt_of_horizon_lt ha1.le hK hKL hg0 hV.2 hW.1

/-- The finite canonical optimal loss is weakly monotone in the horizon. -/
theorem roundOptimalLoss_mono_of_horizon_le {K L : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) (hKL : K ≤ L) :
    roundOptimalLoss K a g θ R ≤ roundOptimalLoss L a g θ R := by
  rcases eq_or_lt_of_le hKL with rfl | hlt
  · exact le_rfl
  · exact (roundOptimalLoss_lt_of_horizon_lt ha0 ha1 hg0 hg1 hθ hR hK hlt).le

/-- Every positive finite-horizon optimal loss is below the explicit
infinite-horizon optimal loss. -/
theorem roundOptimalLoss_le_roundOptimalLossInf {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    roundOptimalLoss K a g θ R ≤ roundOptimalLossInf a g θ R := by
  refine ge_of_tendsto (tendsto_roundOptimalLoss ha0 ha1 hg0 hg1 hθ hR) ?_
  filter_upwards [eventually_ge_atTop K] with L hL
  exact roundOptimalLoss_mono_of_horizon_le ha0 ha1 hg0 hg1 hθ hR hK hL

/-- In fact every positive finite-horizon optimal loss is strictly below the
infinite-horizon limit: one more round already gives a strictly larger value. -/
theorem roundOptimalLoss_lt_roundOptimalLossInf {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    roundOptimalLoss K a g θ R < roundOptimalLossInf a g θ R := by
  calc
    roundOptimalLoss K a g θ R < roundOptimalLoss (K + 1) a g θ R :=
      roundOptimalLoss_lt_of_horizon_lt ha0 ha1 hg0 hg1 hθ hR hK (by omega)
    _ ≤ roundOptimalLossInf a g θ R :=
      roundOptimalLoss_le_roundOptimalLossInf ha0 ha1 hg0 hg1 hθ hR (by omega)

/-- The infinite-horizon optimal loss is weakly monotone in the loss discount. -/
theorem roundOptimalLossInf_le_of_discount_le {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    roundOptimalLossInf a g θ R ≤ roundOptimalLossInf a h θ R := by
  have hh0 : 0 < h := hg0.trans_le hgh
  have hg1 : g < 1 := hgh.trans_lt hh1
  refine le_of_tendsto_of_tendsto
    (tendsto_roundOptimalLoss ha0 ha1 hg0 hg1 hθ hR)
    (tendsto_roundOptimalLoss ha0 ha1 hh0 hh1 hθ hR) ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hV := roundOptimalPlan_leastLoss (K := K) (g := g)
    ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hW := roundOptimalPlan_leastLoss (K := K) (g := h)
    ha0 ha1 hh0 hh1 hθ hR (by omega)
  exact roundLeastLoss_loss_le_of_discount_le hg0.le hgh hV.2 hW.1

/-- Raising the count discount weakly lowers the infinite-horizon optimal loss. -/
theorem roundOptimalLossInf_anti_of_a_le {a b g θ R : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    roundOptimalLossInf b g θ R ≤ roundOptimalLossInf a g θ R := by
  have ha1 : a < 1 := hab.trans_lt hb1
  have hb0 : 0 < b := ha0.trans_le hab
  refine le_of_tendsto_of_tendsto
    (tendsto_roundOptimalLoss hb0 hb1 hg0 hg1 hθ hR)
    (tendsto_roundOptimalLoss ha0 ha1 hg0 hg1 hθ hR) ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hV := roundOptimalPlan_leastLoss (K := K) (a := a)
    ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hW := roundOptimalPlan_leastLoss (K := K) (a := b)
    hb0 hb1 hg0 hg1 hθ hR (by omega)
  exact roundLeastLoss_loss_le_of_a_le ha0.le hab hθ.le hg0.le hV.1 hW.2

/-- The explicit infinite-horizon optimal loss has exact stock homogeneity. -/
theorem roundOptimalLossInf_scale {a g θ R c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hc : 0 < c) :
    roundOptimalLossInf a g θ (c * R) =
      c ^ (-θ) * roundOptimalLossInf a g θ R := by
  have hD := roundPeakDInf_pos (a := a) (g := g) (θ := θ)
    ha0 ha1 hg0 hg1 hθ (roundFirstBanCrossing a g θ)
  unfold roundOptimalLossInf roundBanCandVLossInf
  rw [show c * R / roundPeakDInf a g θ (roundFirstBanCrossing a g θ) =
    c * (R / roundPeakDInf a g θ (roundFirstBanCrossing a g θ)) by ring]
  rw [Real.mul_rpow hc.le (div_nonneg hR.le hD.le)]
  ring

/-- A larger stock has strictly smaller infinite-horizon optimal loss. -/
theorem roundOptimalLossInf_lt_of_stock_lt {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hRS : R < S) :
    roundOptimalLossInf a g θ S < roundOptimalLossInf a g θ R := by
  let c := S / R
  have hc : 0 < c := div_pos (hR.trans hRS) hR
  have hc1 : 1 < c := by
    dsimp [c]
    exact (one_lt_div hR).2 hRS
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  rw [← hSR, roundOptimalLossInf_scale ha0 ha1 hg0 hg1 hθ hR hc]
  have hfactor : c ^ (-θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hc1 (by linarith)
  have hpos := roundOptimalLossInf_pos ha0 ha1 hg0 hg1 hθ hR
  simpa using mul_lt_mul_of_pos_right hfactor hpos

/-- The canonical finite optimal plan scales exactly with the stock. -/
theorem roundOptimalPlan_roundScale (K : ℕ) (a g θ R c : ℝ) :
    roundOptimalPlan K a g θ (c * R) =
      roundScale c (roundOptimalPlan K a g θ R) := by
  exact roundBanCandV_roundScale K a g θ R c (roundOptimalBan K a g θ)

/-- The explicit infinite optimal plan scales exactly with the stock. -/
theorem roundOptimalPlanInf_roundScale (a g θ R c : ℝ) :
    roundOptimalPlanInf a g θ (c * R) =
      roundScale c (roundOptimalPlanInf a g θ R) := by
  funext t
  by_cases h : t ≤ roundFirstBanCrossing a g θ
  · simp only [roundOptimalPlanInf, roundBanCandVInf, ite_eq_left h, roundScale_apply]
    ring
  · simp only [roundOptimalPlanInf, roundBanCandVInf, ite_eq_right h, roundScale_apply]
    ring

/-- A larger loss discount weakly lowers infinite-horizon optimal power. -/
theorem roundOptimalLInf_anti_of_discount_le {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g ≤ h) (hh1 : h < 1)
    (hθ : 0 < θ) (hR : 0 < R) :
    roundOptimalLInf a h θ R ≤ roundOptimalLInf a g θ R := by
  have hh0 : 0 < h := hg0.trans_le hgh
  have hg1 : g < 1 := hgh.trans_lt hh1
  have hloss := roundOptimalLossInf_le_of_discount_le
    ha0 ha1 hg0 hgh hh1 hθ hR
  have hgpos := roundOptimalLossInf_pos ha0 ha1 hg0 hg1 hθ hR
  unfold roundOptimalLInf
  rw [neg_le_neg_iff]
  exact Real.logb_le_logb_of_le (by norm_num) hgpos hloss

/-- Raising the count discount weakly raises infinite-horizon optimal power. -/
theorem roundOptimalLInf_mono_of_a_le {a b g θ R : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) :
    roundOptimalLInf a g θ R ≤ roundOptimalLInf b g θ R := by
  have ha1 : a < 1 := hab.trans_lt hb1
  have hb0 : 0 < b := ha0.trans_le hab
  have hloss := roundOptimalLossInf_anti_of_a_le
    ha0 hab hb1 hg0 hg1 hθ hR
  have hbpos := roundOptimalLossInf_pos hb0 hb1 hg0 hg1 hθ hR
  unfold roundOptimalLInf
  rw [neg_le_neg_iff]
  exact Real.logb_le_logb_of_le (by norm_num) hbpos hloss

/-- A larger stock has strictly greater infinite-horizon optimal power. -/
theorem roundOptimalLInf_lt_of_stock_lt {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hRS : R < S) :
    roundOptimalLInf a g θ R < roundOptimalLInf a g θ S := by
  have hloss := roundOptimalLossInf_lt_of_stock_lt
    ha0 ha1 hg0 hg1 hθ hR hRS
  have hSpos := roundOptimalLossInf_pos ha0 ha1 hg0 hg1 hθ (hR.trans hRS)
  unfold roundOptimalLInf
  rw [neg_lt_neg_iff]
  exact Real.logb_lt_logb (by norm_num) hSpos hloss

end SafeAgents.TwoRates
