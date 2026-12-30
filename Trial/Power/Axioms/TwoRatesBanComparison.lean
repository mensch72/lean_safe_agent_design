import Trial.Power.Axioms.TwoRatesRoundClosedForms

/-!
# Comparisons between the initial-ban and no-ban round candidates
-/

namespace SafeAgents

namespace TwoRates

open Finset

/-- The normalised peak weight `b ^ s / H_s` strictly decreases with `s`. -/
theorem roundPeakH_pow_div_succ_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    b ^ (s + 1) / roundPeakH a b (s + 1) < b ^ s / roundPeakH a b s := by
  rw [div_lt_div_iff₀ (roundPeakH_pos ha hb (s + 1)) (roundPeakH_pos ha hb s)]
  rw [roundPeakH_succ_b, pow_succ]
  nlinarith [mul_pos (pow_pos hb s) (pow_pos ha (s + 1))]

/-- Raising the first tail ratio to `θ + 1` preserves its strict decrease in the
initial ban length. -/
theorem roundBanRho_pow_succ_lt {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (s : ℕ) :
    roundBanRho a g θ (s + 1) ^ (θ + 1) < roundBanRho a g θ s ^ (θ + 1) := by
  rw [roundBanRho_pow ha0 ha1 hg0 hθ, roundBanRho_pow ha0 ha1 hg0 hθ]
  have hp : 0 < roundPeakB a g θ := roundPeakB_pos ha0 hg0
  have h := roundPeakH_pow_div_succ_lt ha0 hp s
  have hfactor : 0 < g / (1 - a) := div_pos hg0 (sub_pos.2 ha1)
  have hmul := mul_lt_mul_of_pos_left h hfactor
  convert hmul using 1 <;> field_simp <;> ring

/-- The first tail ratio strictly decreases when the initial ban is extended by one date. -/
theorem roundBanRho_succ_lt {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (s : ℕ) :
    roundBanRho a g θ (s + 1) < roundBanRho a g θ s := by
  apply (Real.rpow_lt_rpow_iff
    (roundBanRho_pos ha0 ha1 hg0 (s + 1)).le
    (roundBanRho_pos ha0 ha1 hg0 s).le (by linarith : 0 < θ + 1)).1
  exact roundBanRho_pow_succ_lt ha0 ha1 hg0 hθ s

/-- The first tail ratio is strictly antitone in the initial ban length. -/
theorem strictAnti_roundBanRho {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) :
    StrictAnti (fun s : ℕ => roundBanRho a g θ s) :=
  strictAnti_nat_of_succ_lt (roundBanRho_succ_lt ha0 ha1 hg0 hθ)

/-- Every positive initial ban has a smaller first tail ratio than the no-ban candidate. -/
theorem roundBanRho_lt_roundC0 {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) {s : ℕ} (hs : 0 < s) :
    roundBanRho a g θ s < roundC0 a g θ := by
  have h := strictAnti_roundBanRho ha0 ha1 hg0 hθ hs
  simpa only [roundBanRho_zero ha1] using h

/-- The no-ban first ratio is strictly larger than the geometric tail ratio. -/
theorem roundK_lt_roundC0 {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) :
    roundK g θ < roundC0 a g θ := by
  apply (Real.rpow_lt_rpow_iff (roundK_pos hg0).le (roundC0_pos ha1 hg0).le
    (by linarith : 0 < θ + 1)).1
  rw [roundK_pow hg0 hθ, roundC0_pow ha1 hg0 hθ]
  apply (lt_div_iff₀ (sub_pos.2 ha1)).2
  nlinarith [mul_pos hg0 ha0]

end TwoRates

end SafeAgents
