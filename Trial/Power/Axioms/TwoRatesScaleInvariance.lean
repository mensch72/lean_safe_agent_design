import Trial.Power.Axioms.TwoRatesConvexity
import Trial.Power.Axioms.TwoRatesPolicy

/-!
# Scale invariance of the two-rates round problem

Multiplying every count by a positive constant multiplies total use by the same
constant and the loss by `c ^ (-θ)`.  Thus least-loss plans at different positive
stock levels are exactly scaled copies of one another.  The explicit candidates
are linear in the stock level, including at zero and negative formal parameter
values; positivity is needed only when interpreting them as plans.
-/

namespace SafeAgents.TwoRates

open Finset

/-- Scale every count in a round profile by `c`. -/
noncomputable def roundScale (c : ℝ) (V : ℕ → ℝ) : ℕ → ℝ :=
  fun t => c * V t

@[simp] theorem roundScale_apply (c : ℝ) (V : ℕ → ℝ) (t : ℕ) :
    roundScale c V t = c * V t := rfl

@[simp] theorem roundScale_one (V : ℕ → ℝ) : roundScale 1 V = V := by
  funext t
  simp

theorem roundScale_roundScale (c d : ℝ) (V : ℕ → ℝ) :
    roundScale c (roundScale d V) = roundScale (c * d) V := by
  funext t
  simp only [roundScale_apply]
  ring

@[simp] theorem roundScale_inv_left {c : ℝ} (hc : c ≠ 0) (V : ℕ → ℝ) :
    roundScale c⁻¹ (roundScale c V) = V := by
  rw [roundScale_roundScale, inv_mul_cancel₀ hc, roundScale_one]

@[simp] theorem roundScale_inv_right {c : ℝ} (hc : c ≠ 0) (V : ℕ → ℝ) :
    roundScale c (roundScale c⁻¹ V) = V := by
  rw [roundScale_roundScale, mul_inv_cancel₀ hc, roundScale_one]

/-- Total use is homogeneous of degree one in the count profile. -/
theorem roundTotalUse_roundScale (a c : ℝ) (K : ℕ) (V : ℕ → ℝ) :
    roundTotalUse a K (roundScale c V) = c * roundTotalUse a K V := by
  unfold roundTotalUse
  calc
    (∑ t ∈ range K, (roundScale c V t - a * roundScale c V (t + 1))) =
        ∑ t ∈ range K, c * (V t - a * V (t + 1)) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [roundScale_apply]
      ring
    _ = c * ∑ t ∈ range K, (V t - a * V (t + 1)) := by
      rw [Finset.mul_sum]

/-- Positive scaling preserves feasibility and multiplies the stock bound by `c`. -/
theorem roundPlan_roundScale {K : ℕ} {a R c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) (hV : RoundPlan K a R V) :
    RoundPlan K a (c * R) (roundScale c V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hV.1]
  · intro t ht
    exact mul_pos hc (hV.2.1 t ht)
  · intro t ht
    have h := mul_le_mul_of_nonneg_left (hV.2.2.1 t ht) hc.le
    simp only [roundScale_apply]
    nlinarith
  · change roundTotalUse a K (roundScale c V) ≤ c * R
    rw [roundTotalUse_roundScale]
    exact mul_le_mul_of_nonneg_left hV.2.2.2 hc.le

/-- A scaled plan can be unscaled, with the stock bound unscaled as well. -/
theorem roundPlan_of_roundScale {K : ℕ} {a R c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) (hV : RoundPlan K a (c * R) (roundScale c V)) :
    RoundPlan K a R V := by
  have h := roundPlan_roundScale (K := K) (a := a) (R := c * R)
    (c := c⁻¹) (V := roundScale c V) (inv_pos.mpr hc) hV
  rw [roundScale_inv_left hc.ne'] at h
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h
  exact h

/-- Feasibility at stock `c * R` is equivalent to feasibility of the unscaled
profile at stock `R`. -/
theorem roundPlan_roundScale_iff {K : ℕ} {a R c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) :
    RoundPlan K a (c * R) (roundScale c V) ↔ RoundPlan K a R V := by
  exact ⟨roundPlan_of_roundScale hc, roundPlan_roundScale hc⟩

/-- The round loss is homogeneous of degree `-θ` under positive scaling. -/
theorem roundLoss_roundScale {g θ c : ℝ} {K : ℕ} {V : ℕ → ℝ}
    (hc : 0 < c) (hV : ∀ t < K, 0 < V t) :
    roundLoss g θ K (roundScale c V) = c ^ (-θ) * roundLoss g θ K V := by
  unfold roundLoss
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hVt := hV t (Finset.mem_range.mp ht)
  rw [roundScale_apply, Real.mul_rpow hc.le hVt.le]
  ring

/-- Positive scaling transports the least-loss property from stock `R` to `c * R`. -/
theorem roundLeastLoss_roundScale {K : ℕ} {a R g θ c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W) :
    ∀ W : ℕ → ℝ, RoundPlan K a (c * R) W →
      roundLoss g θ K (roundScale c V) ≤ roundLoss g θ K W := by
  intro W hW
  let U := roundScale c⁻¹ W
  have hWU : roundScale c U = W := roundScale_inv_right hc.ne' W
  have hU : RoundPlan K a R U := by
    apply roundPlan_of_roundScale (K := K) (a := a) (R := R) (c := c) hc
    rwa [hWU]
  have hVloss := roundLoss_roundScale (g := g) (θ := θ) (K := K)
    (V := V) hc hV.2.1
  have hUloss := roundLoss_roundScale (g := g) (θ := θ) (K := K)
    (V := U) hc hU.2.1
  rw [hVloss, ← hWU, hUloss]
  exact mul_le_mul_of_nonneg_left (hleast U hU) (Real.rpow_pos_of_pos hc _).le

/-- Conversely, scaling reflects as well as preserves the least-loss property. -/
theorem roundLeastLoss_roundScale_iff {K : ℕ} {a R g θ c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) (hV : RoundPlan K a R V) :
    (∀ W : ℕ → ℝ, RoundPlan K a (c * R) W →
      roundLoss g θ K (roundScale c V) ≤ roundLoss g θ K W) ↔
    ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W := by
  constructor
  · intro hleast W hW
    have h := hleast (roundScale c W) (roundPlan_roundScale hc hW)
    rw [roundLoss_roundScale hc hV.2.1, roundLoss_roundScale hc hW.2.1] at h
    exact le_of_mul_le_mul_left h (Real.rpow_pos_of_pos hc (-θ))
  · exact roundLeastLoss_roundScale hc hV

/-- Two least-loss plans at stock levels `R` and `c * R` agree after removing
the scale factor, through the terminal date. -/
theorem roundLeastLoss_eq_roundScale {K : ℕ} {a R g θ c : ℝ} {V W : ℕ → ℝ}
    (hc : 0 < c) (hV : RoundPlan K a R V)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan K a (c * R) W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a (c * R) U →
      roundLoss g θ K W ≤ roundLoss g θ K U)
    (hθ : 0 < θ) (hg : 0 < g) :
    ∀ t ≤ K, roundScale c V t = W t := by
  have hScaled : RoundPlan K a (c * R) (roundScale c V) :=
    roundPlan_roundScale hc hV
  have hScaledLeast := roundLeastLoss_roundScale hc hV hVleast
  exact roundLeastLoss_unique hScaled hW hScaledLeast hWleast hθ hg

/-- At a fixed positive horizon, a larger stock has strictly smaller optimal loss.
No sign or upper-bound hypothesis on `a` is needed beyond existence of the two plans. -/
theorem roundLeastLoss_loss_lt_of_stock_lt {K : ℕ} {a g θ R S : ℝ} {V W : ℕ → ℝ}
    (hR : 0 < R) (hRS : R < S)
    (hV : RoundPlan K a R V)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan K a S W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a S U →
      roundLoss g θ K W ≤ roundLoss g θ K U)
    (hθ : 0 < θ) (hg : 0 < g) (hK : 0 < K) :
    roundLoss g θ K W < roundLoss g θ K V := by
  let c := S / R
  have hc : 0 < c := div_pos (hR.trans hRS) hR
  have hc1 : 1 < c := by
    dsimp [c]
    exact (one_lt_div hR).2 hRS
  have hSR : c * R = S := by
    dsimp [c]
    exact div_mul_cancel₀ S hR.ne'
  rw [← hSR] at hW hWleast
  have hcoords := roundLeastLoss_eq_roundScale hc hV hVleast hW hWleast hθ hg
  have hWloss : roundLoss g θ K W = roundLoss g θ K (roundScale c V) := by
    unfold roundLoss
    apply Finset.sum_congr rfl
    intro t ht
    rw [← hcoords t (Finset.mem_range.mp ht).le]
  rw [hWloss, roundLoss_roundScale hc hV.2.1]
  have hfactor : c ^ (-θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hc1 (by linarith)
  have hpos : 0 < roundLoss g θ K V := roundLoss_pos hg hK hV.2.1
  have h := mul_lt_mul_of_pos_right hfactor hpos
  simpa using h

/-- Equivalently, a larger stock has strictly greater optimal long-term power. -/
theorem roundLeastLoss_roundL_lt_of_stock_lt {K : ℕ} {a g θ R S : ℝ} {V W : ℕ → ℝ}
    (hR : 0 < R) (hRS : R < S)
    (hV : RoundPlan K a R V)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hW : RoundPlan K a S W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a S U →
      roundLoss g θ K W ≤ roundLoss g θ K U)
    (hθ : 0 < θ) (hg : 0 < g) (hK : 0 < K) :
    roundL g θ K V < roundL g θ K W := by
  apply (roundL_lt_iff (V := V) (W := W)
    (roundLoss_pos hg hK hV.2.1) (roundLoss_pos hg hK hW.2.1)).2
  exact roundLeastLoss_loss_lt_of_stock_lt hR hRS hV hVleast hW hWleast hθ hg hK

/-- The explicit no-ban candidate is linear in the stock parameter. -/
theorem roundCandV_roundScale (K : ℕ) (a g θ R c : ℝ) :
    roundCandV K a g θ (c * R) = roundScale c (roundCandV K a g θ R) := by
  funext t
  by_cases ht : t < K
  · by_cases ht0 : t = 0
    · subst t
      simp only [roundCandV, ht, ite_true, roundScale_apply]
      ring
    · simp only [roundCandV, ht, ht0, ite_true, ite_false, roundScale_apply]
      ring
  · simp [roundCandV, roundScale, ht]

/-- The explicit initial-ban candidate is linear in the stock parameter. -/
theorem roundBanCandV_roundScale (K : ℕ) (a g θ R c : ℝ) (s : ℕ) :
    roundBanCandV K a g θ (c * R) s =
      roundScale c (roundBanCandV K a g θ R s) := by
  funext t
  by_cases ht : t < K
  · by_cases hts : t ≤ s
    · simp only [roundBanCandV, ht, hts, ite_true, roundScale_apply]
      ring
    · simp only [roundBanCandV, ht, hts, ite_true, ite_false, roundScale_apply]
      ring
  · simp [roundBanCandV, roundScale, ht]

/-- At unit stock the explicit no-ban candidate is the normalized profile. -/
theorem roundCandV_eq_roundScale_unit (K : ℕ) (a g θ R : ℝ) :
    roundCandV K a g θ R = roundScale R (roundCandV K a g θ 1) := by
  simpa using roundCandV_roundScale K a g θ 1 R

/-- At unit stock the explicit initial-ban candidate is the normalized profile. -/
theorem roundBanCandV_eq_roundScale_unit (K : ℕ) (a g θ R : ℝ) (s : ℕ) :
    roundBanCandV K a g θ R s = roundScale R (roundBanCandV K a g θ 1 s) := by
  simpa using roundBanCandV_roundScale K a g θ 1 R s

/-- The no-ban candidate's loss has the exact stock homogeneity `c ^ (-θ)`. -/
theorem roundLoss_roundCandV_roundScale {K : ℕ} {a g θ R c : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hR : 0 < R) (hc : 0 < c) :
    roundLoss g θ K (roundCandV K a g θ (c * R)) =
      c ^ (-θ) * roundLoss g θ K (roundCandV K a g θ R) := by
  rw [roundCandV_roundScale]
  exact roundLoss_roundScale hc (fun t ht =>
    roundCandV_pos (K := K) (θ := θ) ha0 ha1 hg0 hR ht)

/-- The initial-ban candidate's loss has the exact stock homogeneity `c ^ (-θ)`. -/
theorem roundLoss_roundBanCandV_roundScale {K : ℕ} {a g θ R c : ℝ} (s : ℕ)
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hR : 0 < R) (hc : 0 < c) :
    roundLoss g θ K (roundBanCandV K a g θ (c * R) s) =
      c ^ (-θ) * roundLoss g θ K (roundBanCandV K a g θ R s) := by
  rw [roundBanCandV_roundScale]
  exact roundLoss_roundScale hc (fun t ht =>
    roundBanCandV_pos (K := K) (θ := θ) ha0 ha1 hg0 hR s ht)

end SafeAgents.TwoRates
