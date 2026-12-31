import Trial.Power.Axioms.TwoRatesFixedStateStockValue
import Trial.Power.Axioms.TwoRatesFixedStateValueGeometry

/-!
# Exact stock monotonicity of the fixed-state two-rates value

The merged files show that the fixed-state least-loss value is antitone and
convex in the stock bound, and that it is eventually equal to the loss of the
maximal decay profile.  Here we sharpen that picture in two complementary
directions.

* Below the total use of the maximal decay profile the stock constraint is
  active and the value is strictly decreasing: enlarging the stock strictly
  lowers the least loss.
* At and above that threshold the maximal decay profile is feasible and
  least-loss, so the value is constant: this is the exact plateau threshold.

The strict part uses strict convexity of the round loss and a comparison with
the decay profile at a still larger stock bound.  No differentiability or
implicit-function argument is needed.
-/

namespace SafeAgents.TwoRates

open Finset Set

/-- Strict version of convexity of the fixed-state value in the stock bound:
if two least-loss plans differ at some date of the horizon, then a nontrivial
mixture of their stock bounds gives a strictly smaller value than the
corresponding mixture of the two values. -/
theorem roundFixedStateValue_stock_mix_lt_of_ne
    {K : ℕ} {a R S x g θ l μ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hl : 0 < l) (hμ : 0 < μ) (hlμ : l + μ = 1)
    {V W : ℕ → ℝ}
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a S x g θ W)
    (hne : ∃ t < K, V t ≠ W t) :
    roundFixedStateValue K a (l * R + μ * S) x g θ <
      l * roundFixedStateValue K a R x g θ +
        μ * roundFixedStateValue K a S x g θ := by
  let M := roundMix l μ V W
  have hM : RoundPlanFrom K a (l * R + μ * S) x M :=
    roundPlanFrom_roundMix_stock hl.le hμ.le hlμ hV.1 hW.1
  obtain ⟨Z, hZ⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hM
  rw [roundFixedStateValue_eq hZ, roundFixedStateValue_eq hV,
    roundFixedStateValue_eq hW]
  apply (hZ.2 M hM).trans_lt
  exact roundLoss_roundMix_lt hθ hg hl hμ hlμ
    hV.1.1.2.1 hW.1.1.2.1 hne

/-- The exact plateau threshold: once the maximal decay profile fits the stock
bound, every larger stock bound gives the same fixed-state value, equal to the
loss of that decay profile. -/
theorem roundFixedStateValue_stock_plateau_of_decayUse_le
    {K : ℕ} {a R S x g θ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ) (hx : 0 < x) (hK : 0 < K)
    (hR : x / a ^ (K - 1) ≤ R) (hRS : R ≤ S) :
    roundFixedStateValue K a S x g θ =
      roundFixedStateValue K a R x g θ := by
  have hS : x / a ^ (K - 1) ≤ S := hR.trans hRS
  rw [roundFixedStateValue_eq_roundLoss_roundDecayPlan ha hg hθ hx hK hS,
    roundFixedStateValue_eq_roundLoss_roundDecayPlan ha hg hθ hx hK hR]

/-- Whenever a least-loss plan exists at a stock bound strictly below the
total use of the maximal decay profile, raising the stock strictly lowers the
fixed-state value. -/
theorem roundFixedStateValue_stock_lt_of_lt_decayUse
    {K : ℕ} {a R S x g θ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hx : 0 < x) (hK : 0 < K)
    (hactive : R < x / a ^ (K - 1)) (hRS : R < S)
    {V : ℕ → ℝ} (hV : RoundLeastLossFrom K a R x g θ V) :
    roundFixedStateValue K a S x g θ <
      roundFixedStateValue K a R x g θ := by
  let U := x / a ^ (K - 1)
  let T := max S U + 1
  have hT_S : S < T := by
    dsimp [T]
    linarith [le_max_left S U]
  have hT_U : U < T := by
    dsimp [T]
    linarith [le_max_right S U]
  have hUpos : 0 < U := by
    dsimp [U]
    exact div_pos hx (pow_pos ha _)
  have hTpos : 0 < T := hUpos.trans hT_U
  have hRT : R < T := hRS.trans hT_S
  let W : ℕ → ℝ := roundDecayPlan K a x
  have hW : RoundLeastLossFrom K a T x g θ W :=
    roundLeastLossFrom_roundDecayPlan ha hg hθ hx hK hT_U.le
  -- The two optimal plans must differ somewhere in the horizon, because their
  -- total uses lie on opposite sides of `U`.
  have hne : ∃ t < K, V t ≠ W t := by
    by_contra hnot
    push Not at hnot
    have htotal : roundTotalUse a K V = roundTotalUse a K W := by
      unfold roundTotalUse
      apply Finset.sum_congr rfl
      intro t ht
      have htK : t < K := Finset.mem_range.mp ht
      have hVt : V t = W t := hnot t htK
      have hVt1 : V (t + 1) = W (t + 1) := by
        by_cases hlt : t + 1 < K
        · exact hnot (t + 1) hlt
        · have ht1K : t + 1 = K := by omega
          rw [ht1K, hV.1.1.1]
          dsimp [W]
          exact (roundDecayPlan_terminal a x).symm
      rw [hVt, hVt1]
    have huse : roundTotalUse a K V ≤ R := hV.1.1.2.2.2
    rw [htotal, roundTotalUse_roundDecayPlan ha.ne' hK] at huse
    change R < U at hactive
    linarith
  -- Mix the plan at `R` with the decay plan at `T` so that the mixed stock
  -- bound is exactly `S`.
  let l : ℝ := (T - S) / (T - R)
  let μ : ℝ := (S - R) / (T - R)
  have hden : 0 < T - R := sub_pos.mpr hRT
  have hl : 0 < l := div_pos (sub_pos.mpr hT_S) hden
  have hμ : 0 < μ := div_pos (sub_pos.mpr hRS) hden
  have hlμ : l + μ = 1 := by
    dsimp [l, μ]
    field_simp [hden.ne']
    ring
  have hmixeq : l * R + μ * T = S := by
    dsimp [l, μ]
    field_simp [hden.ne']
    ring
  have hmix := roundFixedStateValue_stock_mix_lt_of_ne ha hg hg1 hθ
    hl hμ hlμ hV hW hne
  rw [hmixeq] at hmix
  have hle : roundFixedStateValue K a T x g θ ≤
      roundFixedStateValue K a R x g θ :=
    roundFixedStateValue_le_of_stock_le hRT.le hV hW
  calc
    roundFixedStateValue K a S x g θ <
        l * roundFixedStateValue K a R x g θ +
          μ * roundFixedStateValue K a T x g θ := hmix
    _ ≤ l * roundFixedStateValue K a R x g θ +
          μ * roundFixedStateValue K a R x g θ := by
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hle hμ.le)
    _ = (l + μ) * roundFixedStateValue K a R x g θ := by ring
    _ = roundFixedStateValue K a R x g θ := by rw [hlμ, one_mul]

/-- The strict decrease in the active stock region, stated directly from
feasibility rather than from an explicitly named least-loss plan. -/
theorem roundFixedStateValue_stock_lt_of_active
    {K : ℕ} {a R S x g θ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hx : 0 < x) (hK : 0 < K)
    (hactive : R < x / a ^ (K - 1)) (hRS : R < S)
    (hfeas : ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V) :
    roundFixedStateValue K a S x g θ <
      roundFixedStateValue K a R x g θ := by
  obtain ⟨U, hU⟩ := hfeas
  obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
  exact roundFixedStateValue_stock_lt_of_lt_decayUse ha hg hg1 hθ
    hx hK hactive hRS hV

/-- In the `a < 1`, `K ≥ 2` regime, feasibility is `0 < x ∧ x < R`, so the
active-region strict decrease takes the concrete form below. -/
theorem roundFixedStateValue_stock_lt_of_active_of_lt_one
    {K : ℕ} {a R S x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hK : 2 ≤ K) (hx : 0 < x) (hxR : x < R)
    (hactive : R < x / a ^ (K - 1)) (hRS : R < S) :
    roundFixedStateValue K a S x g θ <
      roundFixedStateValue K a R x g θ := by
  have hfeas : ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V :=
    (exists_roundPlanFrom_ge_two_iff_of_lt_one ha1 hK).2 ⟨hx, hxR⟩
  exact roundFixedStateValue_stock_lt_of_active ha hg hg1 hθ
    hx (by omega) hactive hRS hfeas

/-- In the `a < 1`, `K ≥ 2` regime the fixed-state value is strictly antitone
on the entire active stock interval `(x, x / a^(K-1))`. -/
theorem strictAntiOn_roundFixedStateValue_stock_active_of_lt_one
    {K : ℕ} {a x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hK : 2 ≤ K) (hx : 0 < x) :
    StrictAntiOn (fun R => roundFixedStateValue K a R x g θ)
      (Ioo x (x / a ^ (K - 1))) := by
  intro R hR S hS hRS
  exact roundFixedStateValue_stock_lt_of_active_of_lt_one ha ha1 hg hg1 hθ
    hK hx hR.1 hR.2 hRS

end SafeAgents.TwoRates
