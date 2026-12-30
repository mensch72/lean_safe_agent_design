import Trial.Power.Axioms.TwoRatesScaleInvariance
import Trial.Power.Axioms.TwoRatesRoundClosedForms

/-!
# Optimality and full-stock use for the two-rates round problem

This file makes the explicit initial-ban optimum reusable and proves the
budget complementary-slackness condition necessary for every least-loss plan.
-/

namespace SafeAgents.TwoRates

open Finset

/-- A least-loss plan for a positive stock over a nonempty horizon uses the
whole stock.  Otherwise a slightly larger scaled copy remains feasible and has
strictly smaller loss. -/
theorem roundTotalUse_eq_of_leastLoss {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (hg : 0 < g) (_hR : 0 < R) (hK : 0 < K) :
    roundTotalUse a K V = R := by
  apply le_antisymm hV.2.2.2
  by_contra hnot
  have hUR : roundTotalUse a K V < R := lt_of_not_ge hnot
  have hU0 : 0 ≤ roundTotalUse a K V := by
    unfold roundTotalUse
    apply Finset.sum_nonneg
    intro t ht
    exact sub_nonneg.mpr (hV.2.2.1 t (Finset.mem_range.mp ht))
  let U := roundTotalUse a K V
  let c := (R + 1) / (U + 1)
  have hU1 : 0 < U + 1 := by dsimp [U]; linarith
  have hc : 1 < c := by
    dsimp [c]
    rw [lt_div_iff₀ hU1]
    dsimp [U] at hUR ⊢
    linarith
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hcU : c * U ≤ R := by
    dsimp [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ hU1]
    dsimp [U] at hUR ⊢
    nlinarith
  let W := roundScale c V
  have hW : RoundPlan K a R W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [W, hV.1]
    · intro t ht
      exact mul_pos hc0 (hV.2.1 t ht)
    · intro t ht
      have h := mul_le_mul_of_nonneg_left (hV.2.2.1 t ht) hc0.le
      simpa only [W, roundScale_apply, mul_assoc, mul_left_comm, mul_comm] using h
    · change roundTotalUse a K W ≤ R
      dsimp [W]
      rw [roundTotalUse_roundScale]
      exact hcU
  have hscale : roundLoss g θ K W = c ^ (-θ) * roundLoss g θ K V := by
    dsimp [W]
    exact roundLoss_roundScale hc0 hV.2.1
  have hfactor : c ^ (-θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hc (by linarith)
  have hpos : 0 < roundLoss g θ K V := roundLoss_pos hg hK hV.2.1
  have hstrict : roundLoss g θ K W < roundLoss g θ K V := by
    rw [hscale]
    simpa using mul_lt_mul_of_pos_right hfactor hpos
  have hle := hleast W hW
  linarith

/-- The no-ban candidate is least-loss at the non-strict threshold, including
equality.  This is the `s = 0` case of the initial-ban certificate. -/
theorem roundCandV_leastLoss_of_threshold_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hcond : a + g * a ^ (θ + 1) ≤ 1) :
    RoundPlan K a R (roundCandV K a g θ R) ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W →
        roundLoss g θ K (roundCandV K a g θ R) ≤ roundLoss g θ K W := by
  have hD0 : roundBanD a g θ 0 ≤ 0 := by
    rw [roundBanD_zero]
    linarith
  have hpeak : roundPeakH a (roundPeakB a g θ) (0 + 1) ≤
      roundPeakH a (roundPeakB a g θ) 0 := by
    have hsub := roundPeakH_succ_sub (g := g) (θ := θ) ha0 0
    have hnonpos : a ^ 0 * roundBanD a g θ 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha0.le 0) hD0
    linarith
  have hρ : 0 + 1 < K → a * roundBanRho a g θ 0 ≤ 1 := by
    intro _
    rw [roundBan_step_iff ha0 ha1 hg0 hθ 0]
    exact hpeak
  have h := roundBanCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK hρ (by intro t ht; omega)
  rwa [roundBanCandV_zero K a g θ R ha1] at h

/-- At the non-strict no-ban threshold, every least-loss plan agrees with the
explicit no-ban candidate through the terminal date. -/
theorem roundCandV_unique_of_leastLoss_of_threshold_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hcond : a + g * a ^ (θ + 1) ≤ 1)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K W ≤ roundLoss g θ K U) :
    ∀ t ≤ K, roundCandV K a g θ R t = W t := by
  have hCand := roundCandV_leastLoss_of_threshold_le
    ha0 ha1 hg0 hg1 hθ hR hK hcond
  exact roundLeastLoss_unique hCand.1 hW hCand.2 hWleast hθ hg0

/-- The first index at which the banned-prefix crossing sequence is negative,
or zero if no such index exists. -/
noncomputable def roundFirstBanCrossing (a g θ : ℝ) : ℕ := by
  classical
  exact if h : ∃ s, roundBanD a g θ s < 0 then Nat.find h else 0

/-- Specification of `roundFirstBanCrossing` when a negative crossing exists. -/
theorem roundFirstBanCrossing_spec {a g θ : ℝ}
    (h : ∃ s, roundBanD a g θ s < 0) :
    roundBanD a g θ (roundFirstBanCrossing a g θ) < 0 ∧
      ∀ j < roundFirstBanCrossing a g θ, 0 ≤ roundBanD a g θ j := by
  classical
  unfold roundFirstBanCrossing
  rw [dite_eq_left h]
  exact ⟨Nat.find_spec h, fun _ hj => le_of_not_gt (Nat.find_min h hj)⟩

/-- The canonical initial-ban length: the first negative crossing, truncated
at the last date of a finite horizon. -/
noncomputable def roundOptimalBan (K : ℕ) (a g θ : ℝ) : ℕ :=
  min (roundFirstBanCrossing a g θ) (K - 1)

/-- The canonical ban length lies in the horizon, has nonnegative crossing
terms before it, and satisfies the first-active-step bound whenever another
date follows. -/
theorem roundOptimalBan_spec {K : ℕ} {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hK : 1 ≤ K) :
    roundOptimalBan K a g θ < K ∧
      (∀ t < roundOptimalBan K a g θ, 0 ≤ roundBanD a g θ t) ∧
      (roundOptimalBan K a g θ + 1 < K →
        a * roundBanRho a g θ (roundOptimalBan K a g θ) ≤ 1) := by
  let s0 := roundFirstBanCrossing a g θ
  let s := min s0 (K - 1)
  have hspec : roundBanD a g θ s0 < 0 ∧
      ∀ j < s0, 0 ≤ roundBanD a g θ j := by
    dsimp [s0]
    exact roundFirstBanCrossing_spec
      (exists_roundBanD_neg ha0 ha1 hg0 hg1 hθ)
  obtain ⟨hsneg, hsmin⟩ := hspec
  change s < K ∧ (∀ t < s, 0 ≤ roundBanD a g θ t) ∧
    (s + 1 < K → a * roundBanRho a g θ s ≤ 1)
  have hsK : s < K := by dsimp [s]; omega
  refine ⟨hsK, ?_, ?_⟩
  · intro t ht
    apply hsmin
    have hle : s ≤ s0 := by dsimp [s]; exact min_le_left _ _
    omega
  · intro hs1
    have hseq : s = s0 := by dsimp [s]; omega
    rw [hseq, roundBan_step_iff ha0 ha1 hg0 hθ s0]
    have hsub := roundPeakH_succ_sub (g := g) (θ := θ) ha0 s0
    have hpow : 0 < a ^ s0 := pow_pos ha0 s0
    have hdiff : roundPeakH a (roundPeakB a g θ) (s0 + 1) -
        roundPeakH a (roundPeakB a g θ) s0 < 0 := by
      rw [hsub]
      exact mul_neg_of_pos_of_neg hpow hsneg
    linarith

/-- The explicit candidate at the canonical ban length is a least-loss plan. -/
theorem roundBanCandV_optimalBan_leastLoss {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    RoundPlan K a R
        (roundBanCandV K a g θ R (roundOptimalBan K a g θ)) ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W →
        roundLoss g θ K (roundBanCandV K a g θ R (roundOptimalBan K a g θ)) ≤
          roundLoss g θ K W := by
  obtain ⟨hsK, hDpre, hρ⟩ := roundOptimalBan_spec ha0 ha1 hg0 hg1 hθ hK
  exact roundBanCandV_leastLoss ha0 ha1 hg0 hg1 hθ hR hsK hρ hDpre

/-- Every least-loss plan agrees through the terminal date with the explicit
candidate at the canonical ban length. -/
theorem roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K W ≤ roundLoss g θ K U) :
    ∀ t ≤ K, roundBanCandV K a g θ R (roundOptimalBan K a g θ) t = W t := by
  have hCand := roundBanCandV_optimalBan_leastLoss ha0 ha1 hg0 hg1 hθ hR hK
  exact roundLeastLoss_unique hCand.1 hW hCand.2 hWleast hθ hg0

/-- The explicit canonical optimum has strictly smaller loss than a feasible
plan exactly when the two differ at some date in the horizon. -/
theorem roundLoss_optimalBan_lt_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W) :
    roundLoss g θ K (roundBanCandV K a g θ R (roundOptimalBan K a g θ)) <
        roundLoss g θ K W ↔
      ∃ t < K, roundBanCandV K a g θ R (roundOptimalBan K a g θ) t ≠ W t := by
  have hCand := roundBanCandV_optimalBan_leastLoss ha0 ha1 hg0 hg1 hθ hR hK
  exact roundLeastLoss_lt_iff hCand.1 hW hCand.2 hθ hg0

/-- If the crossing sequence is already negative at zero, its first negative
crossing is zero. -/
theorem roundFirstBanCrossing_eq_zero_of_neg_at_zero {a g θ : ℝ}
    (h0 : roundBanD a g θ 0 < 0) :
    roundFirstBanCrossing a g θ = 0 := by
  have hspec := roundFirstBanCrossing_spec (a := a) (g := g) (θ := θ) ⟨0, h0⟩
  by_contra hne
  have hpos : 0 < roundFirstBanCrossing a g θ := Nat.pos_of_ne_zero hne
  exact (not_le_of_gt h0) (hspec.2 0 hpos)

/-- In the strict no-ban regime the canonical ban length is zero. -/
theorem roundOptimalBan_eq_zero_of_threshold_lt {K : ℕ} {a g θ : ℝ}
    (hcond : a + g * a ^ (θ + 1) < 1) :
    roundOptimalBan K a g θ = 0 := by
  have h0 : roundBanD a g θ 0 < 0 := by
    rw [roundBanD_zero]
    linarith
  rw [roundOptimalBan, roundFirstBanCrossing_eq_zero_of_neg_at_zero h0]
  simp

/-- In a strict ban regime with at least two rounds, the canonical optimum has
a positive initial ban. -/
theorem roundOptimalBan_pos_of_strict_ban {K : ℕ} {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hK : 2 ≤ K) (hban : 1 < a + g * a ^ (θ + 1)) :
    0 < roundOptimalBan K a g θ := by
  obtain ⟨hsneg, _⟩ := roundFirstBanCrossing_spec
    (a := a) (g := g) (θ := θ) (exists_roundBanD_neg ha0 ha1 hg0 hg1 hθ)
  have hfirst : 0 < roundFirstBanCrossing a g θ := by
    by_contra h
    have hz : roundFirstBanCrossing a g θ = 0 := by omega
    rw [hz, roundBanD_zero] at hsneg
    linarith
  dsimp [roundOptimalBan]
  omega

end SafeAgents.TwoRates
